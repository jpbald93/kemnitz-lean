# Zenodo deposit — Kemnitz's conjecture in Lean 4 (kit)

**PUBLISHED 2026-12-08 — DOI `10.5281/zenodo.24984961` (concept `10.5281/zenodo.24984960`),
record 24984961, state `published`.** Josh uploaded it himself from the paste-ready text, which is
why the token was never used. What the record holds, read back from the API:

| field | record | note |
|---|---|---|
| file | `Kemnitz's conjecture in Lean 4(1).pdf`, 143 628 B, md5 `de1081ca…` | the earlier build, sha256 `85567948…0b77`; same 10-page text as `7b81076e…`, the deposit zip is not on the record |
| title | as below | exact |
| creator | `Bald, Joshua`, ORCID `0009-0002-1317-6489` | affiliation empty |
| description | 343 words | the abstract verbatim — correct |
| type, date, licence | Preprint, 2026-12-08, CC BY 4.0 | correct |
| version, keywords, related identifiers | empty | optional, unfilled |

The kit below is kept for the record and for a metadata edit or a new version.

## Resource type

**Publication → Preprint.** (The deposit is released with it on GitHub; the record itself is the paper.)

## Title

```
Kemnitz's conjecture in Lean 4: Reiher's theorem and the zero-sum constants of finite abelian groups of rank at most two
```

## Authors

```
Bald, Josh
ORCID: 0009-0002-1317-6489
Affiliation: Independent researcher, Ontario, Canada
```

## Description

`DESCRIPTION_plain.txt` (475 words) — the paper's abstract verbatim, then one paragraph naming the
repository, the pin, the battery, and the REFRAME scope. `DESCRIPTION_html.txt` is the same in HTML
paragraphs for Zenodo's rich-text field. Do not reword the abstract: it is the paper's own text.

## Fields

| field | value |
|---|---|
| publication date | 2026-12-08 |
| version | 1.0.0 |
| language | eng |
| access right | open |
| licence | CC BY 4.0 |
| keywords | Kemnitz conjecture; zero-sum problems; Davenport constant; Erdős–Ginzburg–Ziv constant; Reiher's theorem; Lean 4; formal mathematics |

Related identifiers:

| identifier | relation |
|---|---|
| https://github.com/jpbald93/kemnitz-lean | isSupplementedBy |
| https://github.com/jpbald93/kemnitz-lean/tree/v1.0.0 | isVersionOf |

## Files

| file | sha256 | size |
|---|---|---|
| `Kemnitz's conjecture in Lean 4.pdf` (upload as `Kemnitz's conjecture in Lean 4.pdf`) | `7b81076e0d658499bd33c8977829e1d11a483967b6e4c5033aaccaff96ffabc9` | 143 610 B |
| `Paper-Kemnitz-deposit.zip` | `47853f3d1b2168bc80224ba4164180b19b394f84d614f783313ee8b40c141813` | 609 561 B |

Both are the release assets of tag `v1.0.0`, byte-identical to the copies verified from a fresh clone
of the tag (77/77 repository files, 69/69 inside the zip).

## Upload (API)

Zenodo's deposit API, with a personal access token that has `deposit:write` (and `deposit:actions`
to publish):

1. `POST https://zenodo.org/api/deposit/depositions` — create an empty deposition, `{}`.
2. `PUT <links.bucket>/<filename>` — one file per request, raw bytes, `Content-Type:
   application/octet-stream`.
3. `PUT /api/deposit/depositions/<id>` — the metadata block (`upload_type: publication`,
   `publication_type: preprint`, creators, description from `DESCRIPTION_html.txt`, licence
   `cc-by-4.0`, keywords, version `1.0.0`, the two related identifiers).
4. `GET /api/deposit/depositions/<id>` — read back: title, creators, ORCID, licence, both file sizes.
5. `POST /api/deposit/depositions/<id>/actions/publish` — publishes and mints the DOI. Irreversible.

After publishing: read the record back at `/api/records/<id>`, confirm the files' sha256 against the
table above, and record the DOI (and the concept DOI) in `VERIFICATION.md`, `README_DEPOSIT.md`,
`PAPER.md`, `CITATION.cff`, the repository README and the GitHub release notes — then re-pack,
re-push and re-tag as `v1.0.1` if the paper text is touched, or as a metadata-only commit if only the
records change.

`upload.py` in this directory does steps 1–4 and stops before publishing unless `--publish` is passed.
