import Projections.DilateLog

namespace Projections.Dilate

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

/-! # Arbitrary output couplings, and the finite-set power bound -/

open Projections.Dilate.Dist

theorem substitute (P : Dist α) (x y : α → G) (a b : ℤ) :
    (P.map (fun z => a • x z + b • y z)).H ≤
      (((P.map x).sc a).cv ((P.map y).sc b)).H + self (P.map x) := by
  let Q := P.map x
  let T := P.map y
  have h := relay P Q (fun i => b • y i) (fun i => -x i) a
  have hm : P.map (fun i => -x i) = Q.sc (-1) := by
    simp only [Q,sc,Dist.map_map,neg_one_smul]
  have hn : P.map (fun i => b • y i) = T.sc b := (Dist.map_map ..).symm
  have he (i : α) : b • y i - a • -x i = a • x i + b • y i := by
    rw [smul_neg,sub_neg_eq_add,add_comm]
  simp only [he,hm,hn] at h
  rw [cv_comm (T.sc _),cv_comm (Q.sc (-1))] at h
  unfold self
  unfold Q T at h
  linarith only [h]

theorem maximal_output {H : ℕ} (hH : 2^16 ≤ H) {a b : ℤ}
    (ha : a.natAbs ≤ H) (hb : b.natAbs ≤ H) (P : Dist α) (x y : α → G) :
    (P.map (fun z => a • x z + b • y z)).H ≤ M (P.map x) (P.map y) +
      (bin H + 473 * √(bin H) + 952)*D true (P.map x) (P.map y) := by
  linarith only [substitute P x y a b, maximal_log hH ha hb (P.map x) (P.map y),
    self_le (P.map x) (P.map y), d_le_D true (P.map x) (P.map y)]

theorem independent_output {H : ℕ} (hH : 2^1024 ≤ H) {a b : ℤ}
    (ha : a.natAbs ≤ H) (hb : b.natAbs ≤ H) (P : Dist α) (x y : α → G) :
    (P.map (fun z => a • x z + b • y z)).H ≤ M (P.map x) (P.map y) +
      (2*bin H + 91*bin (bin H) + 192)*d (P.map x) (P.map y) := by
  unfold bin
  linarith only [substitute P x y a b, independent_log hH ha hb (P.map x) (P.map y),
    self_le (P.map x) (P.map y)]

/-- Two signed dilates of two finite nonempty sets in any abelian group.
Here bin H is the binary logarithm. -/
theorem cardinality {H : ℕ} (hH : 2^16 ≤ H) {a b : ℤ}
    (ha : a.natAbs ≤ H) (hb : b.natAbs ≤ H)
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    let N := Real.sqrt ((A.card:ℝ) * B.card)
    let K := (dilates 1 1 A B).card / N
    ((dilates a b A B).card:ℝ) ≤ N * K^(bin H + 473 * √(bin H) + 952) := by
  have hh : (16:ℝ) ≤ bin H := by exact_mod_cast bin_lb hH
  have hp : 0 ≤ bin H + 473 * √(bin H) + 950 := by linarith [sqrt_nonneg (bin H)]
  have h := card_dilates hp (maximal_log hH hb ha) hA hB
  rw [show bin H + 473 * √(bin H) + 950 + 2 = bin H + 473 * √(bin H) + 952 by ring] at h
  exact h

end
end Projections.Dilate

