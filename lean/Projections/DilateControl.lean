import Projections.DilateChannel

namespace Projections.Dilate

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

/-- A prefix and two independent noise packets, one of which is scaled. -/
def digitLaw (P Q : Dist G) (e f : ℤ) := ((P.cv Q).sc e).cv ((P.cv Q).sc f)

def carrier (P Q : Dist G) (n j : ℕ) (e f : ℤ) :=
  ((Z P Q n).cv ((Z P Q n).sc (2^j))).cv (digitLaw P Q e f)

/-- The estimates available on a near maximizer when the sum can be coupled. -/
structure MaxControl (P Q : Dist G) (C : ℝ) : Prop where
  pos : 0 < C
  init : ∀ n : ℕ, 0 < n → (Z P Q n).H - M P Q ≤ 24 * n * D true P Q
  grow : ∀ n : ℕ, 0 < n →
    C * ((Z P Q (2*n)).H - (Z P Q n).H - D true P Q) ≤ 44 * n * D true P Q
  step : ∀ (n j : ℕ) (e f : ℤ), 0 < n →
    C * (D true (carrier P Q n j e f) (carrier P Q n j e f) - D true P Q) ≤
      64 * n * D true P Q + ((carrier P Q n j e f).H - M P Q)

/-- The estimates available when only the independent sum is counted.
The range N of the inequalities can be specified arbitrarily in advance. -/
structure IndControl (P Q : Dist G) (C : ℝ) (N : ℕ) : Prop where
  pos : 0 < C
  init : (Z P Q 1).H - M P Q ≤ 24 * d P Q
  grow : ∀ n : ℕ, 0 < n → n ≤ N →
    C * ((Z P Q (2*n)).H - (Z P Q n).H - d P Q) ≤
      d P Q + ((Z P Q n).H - M P Q)

end
end Projections.Dilate

