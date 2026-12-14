# The complete list and sharp threshold for A350046

The precise claim in [Direct.lean](Direct.lean) uses Mathlib's factorization of the factorial. For each pair of consecutive primes at most m the absolute difference of their exponents must never be a product of two natural numbers both greater than 1. We start at m = 2 as in [OEIS A350046](https://oeis.org/A350046).

| Theorem | Conclusion |
| --- | --- |
| `factorial_exception_list` in Direct.lean | The qualifying integers are exactly 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 32, 35, 162, 163. |
| `FactorialGaps.fifteen` in Exact.lean | The solution set has cardinality 15. |
| `FactorialGaps.sharp` in Exact.lean | 1,799 is the **least** N such that every m ≥ N has a positive exponent gap divisible by 4. |

The last property allows gaps larger than four. It makes no assertion that a gap equal to four always occurs. The verification concerns the mathematical statement. It cannot establish priority or serve as external peer review.

## How to reproduce

Install Git and [elan](https://github.com/leanprover/elan). Use an extracted copy of this directory and keep its pinned manifest. These steps need an internet connection and substantial time and disk space. Lean 4.35.0 is intentional. The other project in the bundle uses a different toolchain. Use a low thread count on machines with limited RAM.

```sh
export LEAN_NUM_THREADS=1
bash setup-exact.sh
lake build Bridge
lake env lean AuditBridge.lean
```

This smaller build checks the complete finite range and a theorem with Schoenfeld's bound written as an argument. The step that removes that argument can be reproduced in either of two ways.

### Rebuild the dependencies from source

```sh
lake build Exact
lake env lean AuditExact.lean
lake env lean Direct.lean
```

This is the simplest command sequence. The compact GRH project has hundreds of source files. Its compilation can take hours. An advisory about using the Mathlib module system is common.

### Replay the published proof export

This is the route used for the local end-to-end check. It avoids re-elaborating the compact GRH sources. It requires Python 3, curl and zstd in addition to Lean and Git. Allow space for the 5.17 GB uncompressed export and build products. Start with the setup and Bridge commands above. Then run the following from this directory.

```sh
curl -fL https://math.mit.edu/~drew/shortgrh/compact-solution.ndjson.zst -o compact-solution.ndjson.zst
zstd -d compact-solution.ndjson.zst
bash replay-proof.sh
```

[ReplayExport.lean](ReplayExport.lean) uses Lean's own export parser and `Lean.Kernel.Environment.replay`. It starts with the pinned Mathlib environment. Existing names resolve to that environment. It rejects additional axiom declarations, unsafe declarations and partial declarations. Lean checks the remaining declarations before writing the module containing the theorem `riemannHypothesis`. The script checks the published SHA-256 of the uncompressed data first. [finish-replay.sh](finish-replay.sh) places the checked module first on the import path, compiles the same BoundSolution and Exact source files as the source route and prints the final statements and their axiom dependencies.

For all three conclusions, inspect [direct.txt](direct.txt) and [verification.txt](verification.txt) together. A list of axioms by itself does not reveal hypotheses passed as theorem arguments. [bridge-verification.txt](bridge-verification.txt) shows the intermediate step where the estimate still appears. [replay.log](replay.log) records acceptance of the proof terms. This check uses Lean's standard kernel. The local run did not repeat the independent external-checker suite described by MIT.

## Proof structure

- [Wording.lean](Wording.lean) proves that prime exponents decrease weakly, including at the boundary of the prime range. It equates the product-based definition of composite with the gap test.
- [Collision.lean](Collision.lean) and [Pigeon.lean](Pigeon.lean) force equal values of vₚ(m!) + 2p on consecutive primes. Then the exponent gap is 2(q−p), a positive multiple of 4 because p and q are odd.
- [FiniteK.lean](FiniteK.lean), [Four.lean](Four.lean) and [Upper.lean](Upper.lean) cover every m below 2 × 10¹⁸, with the last failure at 1,798. Lean verifies 12,653 jumps with constant exponents, then 4,277 and 59,631 blocks using four nearby primes. Each interval starts where the previous one ends or earlier. The block endpoints and primality tests are checked by kernel reduction. The optional `python3 reproduce_upper.py` independently regenerates the upper witnesses. No external program's reported result is accepted as a premise.
- [Schoenfeld.lean](Schoenfeld.lean) and [Large.lean](Large.lean) use x = √(m/2) ≥ 10⁹ and the interval (x, x + x/(4 log x)]. They derive the prime count from Schoenfeld's explicit inequality for ψ. [Bridge.lean](Bridge.lean) combines the two ranges.
- [BoundSolution.lean](BoundSolution.lean) derives the inequality from a theorem about the Riemann hypothesis and its Lean proof. [Exact.lean](Exact.lean) applies it and gives the final results. This route differs from the printed proof's explicit estimate on θ. The finiteness project in this bundle does not use the Riemann hypothesis.

## Sources and versions

- Lean 4.35.0, Mathlib [56a00585](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679).
- [Compact GRH project](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact) at 72fead10 and [SchoenfeldRH](https://github.com/AndrewVSutherland/schoenfeld-rh-lean/tree/0e52d7b1a83fb548f6395546828a923a2e3d9627) at 0e52d7b1. Both are pinned by setup-exact.sh.
- [Andrew Sutherland's verification archive](https://math.mit.edu/~drew/shortgrh/) supplies the proof export, its checksum and [the small project linking the two results](https://math.mit.edu/~drew/shortgrh/schoenfeld-bound.tar.gz). BoundSolution.lean comes from that project. The setup script and Lake configuration adapt its dependency setup. The original source archives and proof export are retrieved separately.

This formalization was prepared with AI. The checked dependencies are recent machine-verified work. Independent mathematical review remains valuable.

## Additional checks of the local argument

The local proof up to the explicit Schoenfeld premise was also exported and verified separately. A first version of the common-multiple check consumed the reduction budget of con-ron. Splitting the same test into 62 ranges resolved that issue. Both Lean and con-ron accepted the final export. The commands below regenerate it after `lake build Bridge`.

```sh
lake env leanexport Bridge -- FactorialGaps.exact_below_billion_squared FactorialGaps.exact_of_schoenfeld > bridge.ndjson
lake env leanchecker --from-export bridge.ndjson
lake env con-ron --verified --jobs=2 --progress=10000 bridge.ndjson
```

See [the local export hash](bridge.sha256), [the kernel log](verified-bridge-kernel.log) and [the independent checker log](verified-bridge.log). These two checks cover the bridge and its dependencies, including the numerical certificates. The separate check of the upstream proof is recorded in replay.log.
