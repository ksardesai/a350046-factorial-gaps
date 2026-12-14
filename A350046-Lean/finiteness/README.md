# Finiteness of OEIS A350046

This project answers [Devansh Singh’s finiteness question](https://oeis.org/A350046) and proves a generalization using the strong prime number theorem. It also formalizes the argument in the draft that gives an explicit list, with the published numerical estimate visible as a hypothesis. The separate exact project takes another route to that list.

## Reproduce

Install Git and [elan](https://github.com/leanprover/elan), then run these commands from this directory. The first build needs network access and several gigabytes of disk space. The manifest pins dependencies. Keep the two projects in separate directories because they use different Lean versions.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
lake build Statement
lake env lean Direct.lean
lake build
lake env lean Audit.lean
```

The first two Lean checks after the cache download suffice for the original question. The last two commands include the finite calculation. On a larger machine one can increase the thread count. Lean may report advisory warnings about Mathlib's module system. A failed compilation or a dependency on an extra axiom would require investigation.

## Read the claim first

[Direct.lean](Direct.lean) states finiteness without any definitions specific to this project. For each integer m ≥ 2, take consecutive primes p < q ≤ m. A difference is composite precisely when its absolute value is a product a·b with both factors greater than one. This permits 0 and 1. The condition is vacuous for m = 2 because there is just one prime. [Statement.lean](Statement.lean) proves that the exponents decrease weakly and that this formulation agrees with using natural subtraction and testing whether the gap is at most 1 or prime.

| Lean theorem in FactorialGaps | What Lean checks |
| --- | --- |
| `original_finite` | Only finitely many m meet the condition. |
| `long_runs` | For each h ≥ 2 and r ≥ 1, all sufficiently large m have a run of at least r consecutive positive gaps divisible by 2h. |
| `eventually_four` | A positive multiple of 4 occurs for all sufficiently large m. |
| `exact_below` | Below 32,000,000,000,000 the list is exact. A positive multiple of 4 occurs from 1,799 in that range and fails at 1,798. |
| `exact_of_theta` | The full list and sharp threshold follow if `ThetaBound 4000000` holds. |

In the last row the estimate is a theorem argument even though the axiom audit lists only standard axioms. Inspect the theorem types together with their axiom lists in [verification.txt](verification.txt). The other four rows require no such input.

## Proof map

1. [Base.lean](Base.lean) defines the exponent via Mathlib's factorization of m!. [Collision.lean](Collision.lean) uses Legendre's formula near x = √(m/h). The score vₚ(m!) + hp becomes a constant plus the floor of 2hx + h(p−x)²/p.
2. [Pigeon.lean](Pigeon.lean) uses monotonicity and counting to get consecutive primes of equal score. Their gap in exponents is h(q−p). Both primes are odd in this window.
3. [Estimates.lean](Estimates.lean) counts primes in (x, x + x/log²x] assuming |θ(t)−t| ≤ t/(5 log²t) for t ≥ x. [Strong.lean](Strong.lean) proves this for all sufficiently large x using [StrongPNT](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/471f10c8164d59ed782680c5cd5d884e632e43c9/PrimeNumberTheoremAnd/StrongPNT.lean). [Asymptotic.lean](Asymptotic.lean) gives the unconditional finiteness and run results.
4. [FiniteK.lean](FiniteK.lean) checks small inputs and then certifies whole intervals. For the middle range, the selected exponents stay constant until the next relevant prime multiple. [Four.lean](Four.lean) handles larger blocks by four nearby primes. The computations are proved by kernel reduction.
5. [FactorialGaps.lean](FactorialGaps.lean) combines these results for the explicit route. Its hypothesis is the instance of [Broadbent et al., Corollary 11.2](https://arxiv.org/abs/2002.11068) used in the draft. The numerical estimate itself is outside this project's proof.

The file [direct.txt](direct.txt) records the fully expanded finiteness statement. The reference toolchain is Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. This is an AI-generated formalization. It establishes the stated mathematical implications. It cannot certify historical priority or replace human review of the statements.

## Additional proof checks

After compiling the sources, we exported the two principal theorems and their transitive dependencies. Lean's checker replayed the export from an empty environment. The separate con-ron checker also accepted the export in verified mode. See [the Lean replay log](checked-export.log), [the con-ron log](con-ron.log) and [the hash of the local export](finiteness.sha256). The export is generated locally and is omitted from this small archive.

```sh
lake env leanexport Statement -- FactorialGaps.original_finite FactorialGaps.long_runs > finiteness.ndjson
lake env leanchecker --from-export finiteness.ndjson
lake env con-ron --verified --jobs=2 finiteness.ndjson
```
