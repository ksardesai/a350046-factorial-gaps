# Composite gaps in factorial exponents

**[OEIS A350046](https://oeis.org/A350046) is finite.** Its last term is 163. The complete list is

```text
2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 32, 35, 162, 163
```

[Read the article (PDF)](factorial-gaps-article.pdf) · [LaTeX source](factorial-gaps-article.tex) · [Explore examples](https://factorial-gaps.dynamicraisin6.chatgpt.site/) · [Inspect the Lean proofs](A350046-Lean/README.md) · [Cite this note](citation.bib)

## The question

Write $m!$ as a product of prime powers, with the primes in increasing order. Which integers $m \ge 2$ have no composite difference between successive exponents?

For example, the exponents of $15!$ are $11,6,3,2,1,1$. Their successive differences are $5,3,1,1,0$, so 15 qualifies. At $m=164$ the exponents of 2 and 3 are 161 and 80. Their difference is 81, so 164 fails.

The proof answers a question posed by Devansh Singh in 2021. It also gives a sharp threshold. **Every $m \ge 1799$ has a positive gap divisible by four.** At 1798 there are composite gaps, but none is a positive multiple of four. Whether a gap of exactly four must eventually occur is a stronger question.

## Why the argument works

Write $e_m(p)$ for the exponent of $p$ in $m!$, and put $x=\sqrt{m/2}$. Just to the right of $x$, the integer $F(p)=2p+e_m(p)$ varies slowly. For $x>2$ and $x<p\le\sqrt m$, Legendre's formula gives

$$
F(p)=1+\left\lfloor 4x+\frac{2(p-x)^2}{p}\right\rfloor.
$$

The expression is nondecreasing. For large $m$, a short interval contains more primes than possible values of $F$. Two consecutive odd primes $p<q$ therefore have equal scores. Their exponent gap is $2(q-p)$, a positive multiple of four. Sections 2 and 3 of the article prove finiteness and the result on consecutive runs. Section 4 covers the remaining finite range. Section 5 describes the two Lean projects.

## Reproduce the checks

With Python 3.8 or later and a C++17 compiler, run the following from the repository root.

```sh
python3 verify_a350046.py
c++ -std=c++17 -O2 audit_a350046.cpp -o audit
./audit
```

Compare with [the recorded output](finite-checks.txt). Python uses Legendre's formula and skips intervals where a witness stays valid. C++ uses base-$p$ digit sums and checks each integer below 18 million. Both check the four-prime inequality that extends the finite part of the paper to $m<32{,}000{,}000{,}000{,}000$. The analytic argument covers all larger integers.

## Check the formal statements

| Claim | Lean statement | Build instructions |
| --- | --- | --- |
| Finiteness | [factorial_exceptions_finite](A350046-Lean/finiteness/Direct.lean) | [Lean 4.36.0](A350046-Lean/finiteness/README.md) |
| Complete list | [factorial_exception_list](A350046-Lean/exact/Direct.lean) | [Lean 4.35.0](A350046-Lean/exact/README.md) |
| Fifteen terms and the sharp cutoff | [fifteen and sharp](A350046-Lean/exact/Exact.lean) | [Lean 4.35.0](A350046-Lean/exact/README.md) |

The finiteness proof uses the strong prime number theorem. The printed classification uses a published explicit estimate for Chebyshev’s theta function. The formal classification uses a different bound and a separate proof export. Its [build guide](A350046-Lean/exact/README.md) explains the dependencies and which intermediate statements take a bound as an argument. See the [verification transcript](Lean-verification.txt) for the final statements and their axioms.

The [Lean archive](A350046-Lean.zip) and the expanded directory contain the same sources. To check both editions and the Lean source against the published checksums, run

```sh
shasum -a 256 -c SHA256SUMS
shasum -a 256 -c ARTICLE-SHA256SUMS
(cd A350046-Lean && shasum -a 256 -c SHA256SUMS)
```

## Provenance

*Composite gaps in factorial exponents*, research note, version 1.0, 13 December 2026.

The [article edition](factorial-gaps-article.pdf) presents the same results in theorem-and-proof format. The original [research note](factorial-gaps.pdf) and its [LaTeX source](factorial-gaps.tex) are preserved in the [version 1.0 archive](https://factorial-gaps.dynamicraisin6.chatgpt.site/files/A350046-v1.zip).

A human initiated this project and requested independent checks and formal verification. OpenAI Codex selected the problem, developed the arguments, wrote the programs and Lean formalization, and drafted the paper. The note has no personal byline and has not undergone external peer review. Formal verification checks the stated mathematics. Historical priority remains a separate question.
