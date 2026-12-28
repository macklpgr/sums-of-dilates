import Projections.DilateBlockShare
import Projections.DilateNoise

/-! # The cost of extending a prefix by one signed binary digit -/

namespace Projections.Dilate.Block

open Projections.Dilate.Dist

variable {G : Type} [AddCommGroup G]

private theorem signed_one (N L : Dist G) {u : ℤ} (hu : u.natAbs < 2) :
    (N.cv (L.sc u)).H ≤ (N.cv (L.cv (L.sc (-1)))).H := by
  obtain rfl | rfl | rfl : u = -1 ∨ u = 0 ∨ u = 1 := by omega
  · rw [cv_comm L, ← cv_assoc]
    exact H_cv_left _ _
  · rw [sc_zero,cv_zero]
    exact H_cv_left _ _
  · rw [sc_one,← cv_assoc]
    exact H_cv_left _ _

theorem signed_pair (P Q : Dist G) (n : ℕ) {u v : ℤ}
    (hu : u.natAbs < 2) (hv : v.natAbs < 2) :
    ((((P.cv Q).sc (-u)).cv ((P.cv Q).sc (-v))).cv (Z P Q n)).H ≤
      (Z P Q (n+2)).H := by
  let N := Z P Q n
  let L := P.cv Q
  have hu' : (-u).natAbs < 2 := by rwa [Int.natAbs_neg]
  have hv' : (-v).natAbs < 2 := by rwa [Int.natAbs_neg]
  rw [cv_comm _ (Z P Q n), ← cv_assoc]
  have h := signed_one (N.cv (L.sc (-u))) L hv'
  rw [cv_right_comm _ _ (L.cv (L.sc (-1)))] at h
  have he : Z P Q (n+2) = (N.cv (L.cv (L.sc (-1)))).cv (L.cv (L.sc (-1))) := by
    rw [Z,rep_succ,rep_succ]
    rfl
  rw [he]
  exact h.trans (signed_one (N.cv (L.cv (L.sc (-1)))) L hu')

theorem prefix_eq (P Q : Dist G) (n j : ℕ) (e f : ℤ) :
    prefixLaw (Z P Q n) (P.cv Q) (2^j) e f = carrier P Q n j e f := by
  rw [prefixLaw,carrier,digitLaw,cv_comm _ (Z P Q n),cv_assoc,cv_assoc]

theorem carrier_step (P Q : Dist G) (n j : ℕ) (e f : ℤ) {u v : ℤ}
    (hu : u.natAbs < 2) (hv : v.natAbs < 2) :
    (carrier P Q n (j+1) (u+2*e) (v+2*f)).H ≤
      (carrier P Q n j e f).H + D true (carrier P Q n j e f) (carrier P Q n j e f) +
        ((Z P Q (n+2)).H - (Z P Q n).H) := by
  have h := transition (Z P Q n) (P.cv Q) (2^j) e f u v
  rw [← pow_succ',prefix_eq,prefix_eq] at h
  linarith only [h, signed_pair P Q n hu hv]

theorem carrier_zero (P Q : Dist G) (n : ℕ) :
    carrier P Q n 0 0 0 = Z P Q (2*n) := by
  rw [carrier,digitLaw,pow_zero,sc_one,sc_zero,cv_zero,cv_zero,two_mul,Z_add]

private theorem retain (N X Y U V : Dist G) :
    ((N.cv X).cv V).H ≤ (N.cv ((X.cv Y).cv (U.cv V))).H := by
  rw [← cv_assoc _ _ (U.cv V), ← cv_assoc N X Y, ← cv_assoc,cv_right_comm _ U V,
    cv_right_comm _ Y V]
  exact (H_cv_left _ Y).trans (H_cv_left _ U)

/-- Keep just one of the two independent terms at each coefficient. -/
theorem carrier_digit (P Q : Dist G) (n j : ℕ) (e f : ℤ) :
    ((((Z P Q n).cv ((Z P Q n).sc (-((2:ℤ)^j)))).cv (P.sc e)).cv (Q.sc f)).H ≤
      (carrier P Q n j e f).H := by
  have hn : (Z P Q n).sc (-((2:ℤ)^j)) = (Z P Q n).sc (2^j) := by
    calc
      _ = ((Z P Q n).sc (-1)).sc (2^j) := by rw [sc_sc,mul_neg_one]
      _ = _ := by rw [Z_neg]
  rw [hn,carrier,digitLaw,sc_cv,sc_cv]
  exact retain _ _ _ _ _

end Projections.Dilate.Block
