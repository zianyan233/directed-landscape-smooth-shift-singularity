# Verification

- `python3 verification/exact_checks.py` checks the parabolic splitting
  identity and loss, mesh exponents, signed constant signal, and normalized
  covariance-block bound with exact fractions.
- `python3 verification/check_lean.py` builds and explicitly elaborates the
  pinned Lean module under the shared lock, then checks all printed axiom
  lists. It writes `lean/build.log`.
- On macOS, `swift verification/render_pdf.swift paper/main.pdf /tmp/landscape-proof.png`
  reopens the PDF, extracts text on each page and renders a contact sheet.
- `shasum -a 256 -c verification/manifest.sha256` verifies the artifact bytes.

The exact checks are supplementary; they neither simulate the Airy₂ process
nor infer an almost-sure result from finitely many samples.
