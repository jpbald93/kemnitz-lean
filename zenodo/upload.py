#!/usr/bin/env python3
"""Create a Zenodo deposition for the Kemnitz paper, upload the two release assets,
set the metadata and report the deposition id and links.

Reads the token from ZENODO_TOKEN. Publishes only with --publish.

    python3 upload.py --dry-run     # build and print the metadata block, no network
    python3 upload.py               # create + upload + set metadata, do NOT publish
    python3 upload.py --publish     # the same, then publish (mints the DOI; irreversible)
"""
import argparse, json, os, sys, urllib.request, hashlib

BASE = 'https://zenodo.org/api'
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
PDF = os.path.join(ROOT, "Kemnitz's conjecture in Lean 4.pdf")
ZIP = os.path.join(ROOT, 'Paper-Kemnitz-deposit.zip')
TODO = os.path.join(HERE, 'DEPOSITION_ID.txt')


def metadata():
    desc = open(os.path.join(HERE, 'DESCRIPTION_html.txt'), encoding='utf-8').read().strip()
    return {
        'metadata': {
            'title': "Kemnitz's conjecture in Lean 4: Reiher's theorem and the zero-sum "
                     "constants of finite abelian groups of rank at most two",
            'upload_type': 'publication',
            'publication_type': 'preprint',
            'publication_date': '2026-12-08',
            'creators': [{
                'name': 'Bald, Josh',
                'orcid': '0009-0002-1317-6489',
                'affiliation': 'Independent researcher, Ontario, Canada',
            }],
            'description': desc,
            'access_right': 'open',
            'license': 'cc-by-4.0',
            'language': 'eng',
            'version': '1.0.0',
            'keywords': ['Kemnitz conjecture', 'zero-sum problems', 'Davenport constant',
                         'Erdos-Ginzburg-Ziv constant', "Reiher's theorem", 'Lean 4',
                         'formal mathematics'],
            'related_identifiers': [
                {'identifier': 'https://github.com/jpbald93/kemnitz-lean',
                 'relation': 'isSupplementedBy', 'scheme': 'url'},
                {'identifier': 'https://github.com/jpbald93/kemnitz-lean/tree/v1.0.0',
                 'relation': 'isVersionOf', 'scheme': 'url'},
            ],
        }
    }


def call(method, url, token=None, data=None, ctype='application/json'):
    req = urllib.request.Request(url, method=method)
    if token:
        req.add_header('Authorization', 'Bearer ' + token)
    body = None
    if data is not None:
        body = data if isinstance(data, bytes) else json.dumps(data).encode()
        req.add_header('Content-Type', ctype)
    try:
        with urllib.request.urlopen(req, body, timeout=300) as r:
            return json.loads(r.read().decode() or '{}')
    except urllib.error.HTTPError as e:
        print(f'{method} {url} -> {e.code}: {e.read().decode()[:600]}', file=sys.stderr)
        raise


def upload_file(bucket, path, token):
    name = os.path.basename(path)
    with open(path, 'rb') as f:
        payload = f.read()
    print(f'uploading {name} ({len(payload)} B, sha256 '
          f'{hashlib.sha256(payload).hexdigest()[:16]}…)')
    return call('PUT', f'{bucket}/{name}', token, payload, 'application/octet-stream')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--publish', action='store_true')
    ap.add_argument('--dry-run', action='store_true')
    a = ap.parse_args()

    if a.dry_run:
        print(json.dumps(metadata(), indent=2, ensure_ascii=False))
        return

    token = os.environ.get('ZENODO_TOKEN')
    if not token:
        sys.exit('ZENODO_TOKEN is not set')

    dep = call('POST', f'{BASE}/deposit/depositions', token, {})
    dep_id = dep['id']
    open(TODO, 'w').write(str(dep_id) + '\n')
    print('deposition', dep_id, dep['links']['html'])

    bucket = dep['links']['bucket']
    for p in (PDF, ZIP):
        upload_file(bucket, p, token)

    got = call('PUT', f"{BASE}/deposit/depositions/{dep_id}", token, metadata())
    print('metadata set; state:', got.get('state'))
    print('files:', [(f['filename'], f['filesize']) for f in got.get('files', [])])

    if a.publish:
        pub = call('POST', f'{BASE}/deposit/depositions/{dep_id}/actions/publish', token)
        print('published:', pub.get('doi'), pub.get('links', {}).get('record_html'))
    else:
        print('not published: review at', dep['links']['html'])


if __name__ == '__main__':
    main()
