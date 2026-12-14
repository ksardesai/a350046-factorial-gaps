Composite gaps in factorial exponents
Research note, version 1.0, 13 December 2026
https://factorial-gaps.dynamicraisin6.chatgpt.site/

Read factorial-gaps.pdf for the proof. The LaTeX source is factorial-gaps.tex.
The two standalone finite computations use Python 3.8+ and C++17.

    python3 verify_a350046.py
    c++ -std=c++17 -O2 audit_a350046.cpp -o audit
    ./audit

The file finite-checks.txt records their outputs. The two programs use
different methods for computing prime exponents and for checking intervals.

For the formal proof, extract A350046-Lean.zip and read the top-level
README.md. Start with finiteness/Direct.lean and exact/Direct.lean for
the mathematical statements in standard notation. Each project has its
own pinned Lean version and instructions. Rebuilds need network access
and substantial time and storage. The proof export for the exact
classification is retrieved separately as documented inside.

Lean-verification.txt records the local checks, with the intermediate
hypotheses visible. SHA256SUMS covers the individual release files.
citation.bib provides a citation by title.

A human initiator requested this project, its independent checks and
formal verification. OpenAI Codex selected the problem, developed the
proofs, wrote the code and formalization, and drafted the note. There is
no personal byline. This is a research note without external peer review.
