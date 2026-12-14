# A350046 in Lean

Start with the [fully expanded finiteness statement](finiteness/Direct.lean) and the [fully expanded classification](exact/Direct.lean). Each uses the absolute difference of exponents in the prime factorization of m! and rules out a product of integers greater than one.

- [Finiteness](finiteness/README.md) uses Lean 4.36.0 and the strong prime number theorem. This answers the original question and proves a result for arbitrarily long runs. It can be checked independently of the large dependency used in the exact classification.
- [Exact list and sharp cutoff](exact/README.md) uses Lean 4.35.0. It proves that the displayed list of 15 terms is complete and that 1,799 is the least threshold for a positive multiple of 4. The proof through 2 × 10¹⁸ − 1 uses only Mathlib and the local files. The infinite tail uses the separate proof of Schoenfeld’s bound.

Both projects contain the source files, pinned dependency manifests and local verification transcripts. Neither requires the earlier informal Python or C++ verifiers. No compiled modules or third-party packages are included. Rebuilding requires Git, elan, network access and disk space. Run commands in the appropriate project directory. See its README for instructions.

The [combined transcript](verification.txt) includes Lean’s printed statements and their axiom dependencies. Each final theorem has only the standard axioms of propositional extensionality, classical choice and quotient soundness. A theorem explicitly taking a bound as a premise is an intermediate result. The final theorems in the two Direct.lean files have no such premise.

SHA256SUMS records the hash of every other file in this bundle. Historical priority and external peer review remain separate questions. This is an AI-generated formalization.
