import Projections.DilateDyadLabels

/-! # Doubling a coefficient by sharing one of the two inputs -/
noncomputable section
namespace Projections.Dilate.Dyad
open ExactShin Real Projections.Dilate.Dist Projections.Dilate.Split
open scoped Classical
variable {G : Type} [AddCommGroup G]

def together (W : Dist G) (a : ℤ) :=
  ((W.sc (-a)).prod (W.prod W)).map (fun z => (z.2.1+z.1,z.2.2+z.1))

lemma joins (W : Dist G) (a : ℤ) : Joins true (bg W a) (bg W a) (together W a) := by
  have hh : bg W a = (W.sc (-a)).cv W := cv_comm _ _
  rw [hh]
  constructor
  · ext t
    simp only [together,ev_map,ev_prod,ev_cv,ev_const,add_comm]
  · ext t
    simp only [together,ev_map,ev_prod,ev_cv,ev_const,add_comm]
  · intro e
    cases e

lemma together_H (W : Dist G) (a : ℤ) : (bg W (2*a)).H ≤ (together W a).out.H := by
  have he : (together W a).out = (W.sc (-(2*a))).cv (W.cv W) := by
    ext t
    simp only [together,out,ev_map,ev_cv,ev_prod,ev_sc,mul_smul,neg_smul,two_smul]
    apply ev_congr
    intro x _
    apply ev_congr
    intro y _
    apply ev_congr
    intro z _
    congr 1
    abel
  rw [he,← cv_assoc,cv_comm (W.sc _)]
  exact H_cv_left _ _

theorem step (W : Dist G) (a b : ℤ) {C : ℝ} (hc : 0 ≤ C)
    (he : best true 1 (-b) ≤ C) :
    C * ((bg W (2*a)).H - (bg W a).H) + ((bg W (a*b)).H - (bg W a).H) ≤
      (2*C+4)*D true W W := by
  have hj := joins W a
  have hl := lift W a b hj
  have hp := project (P:=W) (Q:=W) (L:=W) (T:=W) (f:=negMul a) hj
  let μ := diag W a
  change (together W a).out.H - M (bg W a) (bg W a) +
    (together W a).ev (fun z => D true (μ.given z.1) (μ.given z.2)) ≤ _ at hp
  rw [M_self] at hp
  have hr (z : G × G) : R 1 (-b) (μ.given z.1) (μ.given z.2) ≤
      C * D true (μ.given z.1) (μ.given z.2) :=
    (best_spec true _ _ _ _).trans (mul_le_mul_of_nonneg_right he (D_nonneg _ _ _))
  have ht := (together W a).ev_mono (fun z _ => hr z)
  unfold ev at ht
  rw [FinProb.avg_mul] at ht
  linarith only [hl,ht,mul_le_mul_of_nonneg_left hp hc,
    mul_le_mul_of_nonneg_left (together_H W a) hc]

theorem subadd (W : Dist G) (a b : ℤ) :
    (bg W (a*b)).H + W.H ≤ (bg W a).H + (bg W b).H := by
  let g (z : G × G) := (-b) • z.2
  have h := relay (W.prod W) W Prod.fst g (-a)
  have he : (W.prod W).map (fun x => x.1 - (-a) • g x) = bg W (a*b) := by
    ext t
    simp only [g,ev_map,ev_prod,bg,ev_cv,ev_sc,mul_smul,smul_neg,neg_neg,
      neg_smul,sub_eq_add_neg]
  have hg : (W.prod W).map g = W.sc (-b) := by
    ext t
    simp only [g,ev_map,ev_prod,ev_sc,ev_const]
  rwa [he,hg,map_fst,cv_comm (W.sc _)] at h

end Projections.Dilate.Dyad
