import Projections.DilateButterMain

/-! # Independent entropy at dyadic dilates with an absolute remainder -/
noncomputable section
namespace Projections.Dilate
open Projections.Dilate.Dist
variable {G : Type} [AddCommGroup G]

theorem dyadic_independent_minus (t : ℕ) (P Q : Dist G) :
    (P.cv (Q.sc (-(2:ℤ)^t))).H ≤ M P Q + (2*(t:ℝ)+188)*d P Q := by
  have he := mul_le_mul_of_nonneg_right (Butter.optimal t) (d_nonneg P Q)
  linarith only [Butter.by_test P Q t,Butter.test_spec t P Q,he]

theorem dyadic_independent_plus (t : ℕ) (P Q : Dist G) :
    (P.cv (Q.sc ((2:ℤ)^t))).H ≤ M P Q + (2*(t:ℝ)+191)*d P Q := by
  have hs := channel (Q.sc (-1)) Q P (-(2:ℤ)^t)
  rw [sc_sc,neg_mul_neg,mul_one,cv_comm _ P,cv_comm _ P,← sc_cv,H_neg] at hs
  have hd := double_le Q P
  rw [d_comm] at hd
  linarith only [dyadic_independent_minus t P Q,hd,hs]

end Projections.Dilate
