import Projections.DilateDyadIteration
import Projections.DilateSets

/-! # A bounded remainder for a signed power of two

The constants are absolute, and the argument allows torsion. In the set
estimates the two input sets may be different.
-/
noncomputable section
namespace Projections.Dilate
open Dyad Projections.Dilate.Dist Real
variable {G : Type} [AddCommGroup G]

theorem dyadic_best (t : ℕ) : best true 1 (-(2:ℤ)^t) ≤ (t:ℝ)+37 := by
  change C t ≤ _
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_contra! hc
    have hp : 7 ≤ best true 1 (-(2:ℤ)^t) := by
      change 7 ≤ C t
      linarith [Nat.cast_nonneg (α:=ℝ) t]
    obtain ⟨F,_,P,Q,h⟩ := near_exists (by norm_num : (0:ℝ) < 1/2) (by linarith only [hp] :
      (1:ℝ)/2 ≤ best true 1 (-(2:ℤ)^t))
    have hw : Record (P.cv Q) t := by
      refine ⟨by linarith only [hc],fun s hs => ?_,optimizer hp h⟩
      linarith only [hc,ih s hs]
    have he := mul_le_mul_of_nonneg_right hc.le (D_nonneg true (P.cv Q) (P.cv Q))
    linarith only [hw.opt,hw.full,he]

theorem dyadic_minus (t : ℕ) (P Q : Dist G) :
    (P.cv (Q.sc (-(2:ℤ)^t))).H ≤ M P Q + (t+39:ℝ)*D true P Q := by
  have ht := target_swap 1 (-(2:ℤ)^t) P Q
  rw [sc_one] at ht
  have he := mul_le_mul_of_nonneg_right (dyadic_best t) (D_nonneg true P Q)
  linarith only [ht,best_spec true 1 (-(2:ℤ)^t) P Q,d_le_D true P Q,he]

theorem dyadic_plus (t : ℕ) (P Q : Dist G) :
    (P.cv (Q.sc ((2:ℤ)^t))).H ≤ M P Q + (t+42:ℝ)*D true P Q := by
  have hs := channel (Q.sc (-1)) Q P (-(2:ℤ)^t)
  rw [sc_sc,neg_mul_neg,mul_one,cv_comm _ P,cv_comm _ P,← sc_cv,H_neg] at hs
  have hd := double_le Q P
  rw [d_comm] at hd
  linarith only [dyadic_minus t P Q,hd,hs,d_le_D true P Q]

theorem dyadic_card_minus (t : ℕ) {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    let N := Real.sqrt ((A.card:ℝ) * B.card)
    let K := (dilates 1 1 A B).card / N
    ((dilates 1 (-(2:ℤ)^t) A B).card:ℝ) ≤ N * K^(t+41:ℝ) := by
  have h (P Q : Dist G) : ((P.sc (-(2:ℤ)^t)).cv (Q.sc 1)).H ≤
      M P Q + (t+39:ℝ)*D true P Q := by
    rw [sc_one,cv_comm,M_comm,D_comm]
    exact dyadic_minus t Q P
  simpa only [show (t:ℝ)+39+2 = t+41 by ring] using
    card_dilates (by positivity : 0 ≤ (t+39:ℝ)) h hA hB

theorem dyadic_card_plus (t : ℕ) {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    let N := Real.sqrt ((A.card:ℝ) * B.card)
    let K := (dilates 1 1 A B).card / N
    ((dilates 1 ((2:ℤ)^t) A B).card:ℝ) ≤ N * K^(t+44:ℝ) := by
  have h (P Q : Dist G) : ((P.sc ((2:ℤ)^t)).cv (Q.sc 1)).H ≤
      M P Q + (t+42:ℝ)*D true P Q := by
    rw [sc_one,cv_comm,M_comm,D_comm]
    exact dyadic_plus t Q P
  simpa only [show (t:ℝ)+42+2 = t+44 by ring] using
    card_dilates (by positivity : 0 ≤ (t+42:ℝ)) h hA hB

end Projections.Dilate
