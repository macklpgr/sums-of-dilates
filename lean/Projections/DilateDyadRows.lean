import Projections.DilateDyadCoarse

/-! # Near optimizers with coincident marginal laws -/
noncomputable section
namespace Projections.Dilate.Dyad
open ExactShin Real Projections.Dilate.Dist Projections.Dilate.Split
open scoped Classical
variable {G : Type} [AddCommGroup G]

lemma enlarge (P Q : Dist G) (a : ℤ) :
    (P.cv (Q.sc (-a))).H ≤ (bg (P.cv Q) a).H := by
  rw [bg,sc_cv,cv_comm (P.sc _),← cv_assoc,cv_right_comm P Q]
  exact (H_cv_left _ _).trans (H_cv_left _ _)

lemma enlarge_R (P Q : Dist G) (a : ℤ) :
    R 1 (-a) P Q ≤ (bg (P.cv Q) a).H - (P.cv Q).H + d P Q := by
  have hp := enlarge P Q a
  have hq := enlarge Q P a
  rw [cv_comm Q P] at hq
  rw [R,sc_one,sc_one,cv_comm (P.sc _),d]
  linarith only [hp,hq]

lemma optimizer {P Q : Dist G} {a : ℤ}
    (hC : 7 ≤ best true 1 (-a)) (hn : Near true 1 (-a) P Q (1/2)) :
    (best true 1 (-a)-7)*D true (P.cv Q) (P.cv Q) <
    (bg (P.cv Q) a).H - (P.cv Q).H := by
  have hs : Sees true 1 (-a) P Q 1 (P.cv Q) :=
    ⟨Q,P,⟨(Row.first true _ _ P Q).swap⟩,rfl,cv_comm Q P⟩
  have hu := hn.upper (by linarith only [hC]) hs
  rw [Nat.cast_one] at hu
  have hd := d_le_D true P Q
  rw [d] at hd
  have hr := enlarge_R P Q a
  rw [d] at hr
  rcases le_total (D true P Q) (D true (P.cv Q) (P.cv Q)) with hm|hm
  · linarith only [hn.opt,hu,hd,hr,hm]
  · have ht := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hC)
    linarith only [hn.opt,ht,hd,hr,hn.pos]

end Projections.Dilate.Dyad
