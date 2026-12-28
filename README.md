# Sharp leading exponents for sums of dilates

For a finite set A in an abelian group and an integer λ, let λ·A = {λa : a ∈ A}. Let K = |A + A| / |A| be the doubling constant of A. How large can λ₁·A + … + λₖ·A be?

> **Two dilates.** If |a|, |b| ≤ H, then |a·A + b·A| ≤ K^(L + O(√L)) |A| with L = log₂ H.
>
> **Many dilates.** If |λᵢ| < 2^r for i = 1, …, k, then |λ₁·A + … + λₖ·A| ≤ K^(r + O(√(kr) + k log 2k)) |A|.
>
> **As many dilates as bits.** If r is comparable to k, the exponent is O(k log k / log log k).

The group may have torsion, and all constants are explicit in the paper. There is a version for two different sets A and B, and there are versions for Shannon entropy.

Intervals show that the coefficient 1 of L cannot be lowered, and neither can the coefficient 1 of r when k log 2k is small compared with r.

What was known, and what is still open:

- Boris Bukh ([arXiv:0711.1610](https://arxiv.org/abs/0711.1610)) proved the exponent 7 + 12 Σ log₂(1 + |λᵢ|). Albert Bush and Yi Zhao ([arXiv:1607.04888](https://arxiv.org/abs/1607.04888)) proved 7rk / ln(r + k) when r and k are large and not too far apart.
- Bukh asked whether the exponent is O(k) when r = k. **This question is still open.** The third bound misses it by a factor log k / log log k.

The paper: [PDF](paper/main.pdf), [source](paper/main.tex), [Hexagon 2612.10376](https://hexagonmath.org/2612.10376), [interactive page](https://onlytheorems.com/paper/sums-of-dilates).

## Lean

`lean/` contains a Lean 4 proof of the three bounds for sets, with the constants stated in the paper. The names are in the namespace `Projections.Dilate`:

- `cardinality`: two dilates, for two sets and H ≥ 2^16,
- `Anchor.cardinality`: many dilates,
- `Many.cardinality`: the third bound, with two free parameters,
- `cardinality_lower` and `independent_lower`: the lower bounds for two dilates,
- `Anchor.maximal`, `Anchor.independent`, `maximal_output`, `independent_output`: versions for entropy,
- `dyadic_card_minus`, `dyadic_card_plus`, `dyadic_independent_minus`: a bounded error for powers of two.

The last group and `independent_output` have no written proof in the paper, which says so.

The written proof in the paper is shorter than the formal one and gives smaller constants. In that form it has not been formalized. Section 7 of the paper lists exactly what Lean covers.

The files in this folder were built from scratch on 28 December 2026 with Lean 4.33.1 and Mathlib v4.33.1. All 137 modules were then replayed in Lean's kernel with `leanchecker`. The axioms are `propext`, `Classical.choice` and `Quot.sound`, the standard three. See [audit-output.txt](lean/audit-output.txt). To check it yourself:

```sh
cd lean
lake exe cache get
lake build
lake env leanchecker Projections.DilateAnchorSharp
```

`lake build` also prints the axioms behind the main theorems.

Twelve of the files named `ExactShin…` are adapted from [C3bRecord](https://github.com/Dimweaker/c3b-katz-tao-5435582-2985125), under the MIT licence. Each of them carries the notice.

## Tests

`check/check.py` tests the inequalities of the proof for random laws on small cyclic groups, the passage to the constants, and the lower examples. It needs only Python 3 and takes a second. The expected output is in `check/output.txt`.

```sh
python3 check/check.py
```

## Who did what

AI systems run by Mack Grenfell found and wrote the mathematics. GPT-6.3 Astra, in Codex, found the argument, the bounds and the lower examples, and wrote the Lean proofs. Claude Opus 5.6 re-read this work, found the common proof given in the paper, wrote the paper and the tests, and rebuilt the Lean files.

No person has checked the proofs, and the paper has not been peer reviewed. If you find a mistake, please open an issue.

Code is under the MIT licence. The paper is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
