# Sharp leading exponents for sums of dilates

For a finite nonempty set A in an abelian group and an integer λ, let λ·A = {λa : a ∈ A}. Let K = |A + A| / |A| be the doubling constant of A. How large can λ₁·A + … + λₖ·A be?

> **Two dilates.** If |a|, |b| ≤ H, then |a·A + b·A| ≤ K^(L + O(√L)) |A| with L = log₂ H.
>
> **Many dilates.** If |λᵢ| < 2^r for i = 1, …, k, then |λ₁·A + … + λₖ·A| ≤ K^(r + O(√(kr) + k log 2k)) |A|.
>
> **As many dilates as bits.** For |λᵢ| ≤ 2^k the exponent is at most (1/log 2 + o(1)) k log k / log log k. Here log means natural logarithm. The error is uniform in K.

The group may have torsion, and all constants are explicit in the paper. There is a version for two different sets A and B, and there are versions for Shannon entropy.

Intervals show that the coefficient 1 of L cannot be lowered, and neither can the coefficient 1 of r when k log 2k is small compared with r.

What was known, and what is still open:

- Boris Bukh ([arXiv:0711.1610](https://arxiv.org/abs/0711.1610)) proved the exponent 7 + 12 Σ log₂(1 + |λᵢ|). Albert Bush and Yi Zhao ([arXiv:1607.04888](https://arxiv.org/abs/1607.04888)) proved 7rk / ln(r + k) when r and k are large and not too far apart.
- Bukh asked whether the exponent is O(k) when r = k. **This question is still open.** The third bound misses it by a factor log k / log log k.

Read the [PDF](paper/main.pdf), [source](paper/main.tex), [Hexagon 2612.10376](https://hexagonmath.org/2612.10376), [interactive page](https://onlytheorems.com/paper/sums-of-dilates).

## How to choose the parameters

Let u = ⌈log₂ k⌉. For |λᵢ| < 2^r and any x > 0, the exponent

$$
37k + \frac{ku}{x} + (3u+18r)e^x
$$

suffices. This estimate was already on page 9 of the [first edition](https://github.com/macklpgr/sums-of-dilates/releases/tag/v1.0.0). This revision makes the consequence explicit and verifies it in Lean.

Take r = k + 1 to allow both endpoints. For example, at k = 3 the list (−8, 0, 8) needs r = 4 under the strict inequality. For large k take x = log u − 2 log log u. Then exp x = u/(log u)². Even for r ≤ Dk + 1 with fixed D, only the middle term contributes to the leading coefficient. There is no division by log K, so this includes K = 1.

## Lean

Lean verifies Theorems 1–4 with their stated constants. All names below are in the namespace `Projections.Dilate`.

| Result | Declaration |
| --- | --- |
| Two sets, H ≥ 2^16 | `cardinality` |
| Many terms, both sets of constants | `Anchor.cardinality`, `Many.cardinality_radix` |
| Near-linear bound, old and sharper parameters | `Many.cardinality`, `Many.cardinality_sharp` |
| Signed endpoints and every k ≥ 3 | `Many.cardinality_inclusive`, `Many.cardinality_near_linear`, `Many.cardinality_small_bits` |
| Parameter limit and uniform upper bounds | `Many.tendsto_sharp_ratio`, `Many.cardinality_uniform`, `Many.cardinality_endpoint` |
| Two laws, independent summands, all three entropy bounds | `Anchor.two_laws`, `Anchor.D_difference` |
| Lower examples | `cardinality_lower`, `independent_lower` (sum convention) |
| Further entropy results | `Anchor.maximal`, `Anchor.independent`, `maximal_output`, `independent_output` |
| Powers of two | `dyadic_card_minus`, `dyadic_card_plus`, `dyadic_independent_minus` |

The library defines its charge using X + Y. Reflecting the second law and its coefficients gives X − Y in Theorem 4. The maximal charge takes the supremum over all couplings. The independent charge uses the product law. The proof of the set bounds uses the sum convention directly. See [the formal statements](lean/audit-output.txt) for the quantifiers and definitions.

The formal argument takes a different route through the intermediate constants. Section 7 of the paper explains the differences. The dependent-input extension after Theorem 4, the general mixed-set result in Proposition 11, the basis example and the difference case of Proposition 12 have written proofs only. Proposition 13 has Lean proofs only.

A clean build used Lean 4.33.1 and Mathlib v4.33.1. A separate [kernel replay](lean/replay-output.txt) covered the 145 proof modules, the root module and the audit. The 34 axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.

```sh
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker Projections Audit
```

Twelve of the files named `ExactShin…` are adapted from [C3bRecord](https://github.com/Dimweaker/c3b-katz-tao-5435582-2985125), under the MIT licence. Each of them carries the notice.

## Tests

`check/check.py` tests the inequalities of the proof for random laws on small cyclic groups, the passage to the constants, signed endpoints, torsion, K = 1 and the lower examples. It needs only Python 3 and takes a second. The expected output is in `check/output.txt`.

```sh
python3 check/check.py
```

## Who did what

AI systems run by Mack Grenfell found and wrote the mathematics. GPT-6.3 Astra, in Codex, found the argument, the bounds and the lower examples, and wrote the Lean proofs. Claude Opus 5.6 re-read this work, found the common proof given in the paper, wrote the paper and the tests, and rebuilt the Lean files.

For version 1.1.0 Codex extended the Lean proofs, revised the paper and added tests. Separate Codex agents checked the asymptotic argument, scaling, normalisations and theorem statements.

No person has checked the proofs, and the paper has not been peer reviewed. If you find a mistake, please open an issue.

Code is under the MIT licence. The paper is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
