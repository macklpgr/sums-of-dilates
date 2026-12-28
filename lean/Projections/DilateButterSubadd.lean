import Projections.DilateButterStep

/-! # Composition and subdivision of Hadamard blocks -/
noncomputable section
namespace Projections.Dilate.Butter
open ExactShin Real Projections.Dilate.Dist Projections.Dilate.Split Projections.Dilate.Had
open scoped Classical
variable {G : Type} [AddCommGroup G]

lemma compose_base (J K : G →+ G) (W : Dist G) :
    h 0 (J.comp K) W W + W.H ≤ h 0 J W W + h 0 K W W := by
  let t (z : G × G) := z.1-J (K z.2)
  let f (z : (G × G) × G) := z.1.1-J z.2
  let g (z : (G × G) × G) := z.2-K z.1.2
  have hh := two_channels (W.prod W) W t f g (by
    intro x y hf hg
    have he (z) : t z.1 = f z + J (g z) := by
      unfold t f g
      rw [map_sub]
      abel
    rw [he x,he y,hf,hg]) (by intro _ _ _ _ e; exact sub_left_inj.mp e)
  have ht : (W.prod W).map t = W.cv (negImage W (J.comp K)) := by
    ext r
    simp only [t,ev_map,ev_prod,ev_cv,negImage,sub_eq_add_neg,AddMonoidHom.comp_apply]
  have hf : ((W.prod W).prod W).map f = W.cv (negImage W J) := by
    ext r
    simp only [f,ev_map,ev_prod,ev_cv,ev_const,negImage,sub_eq_add_neg]
  have hg : ((W.prod W).prod W).map g = W.cv (negImage W K) := by
    ext r
    simp only [g,ev_map,ev_prod,ev_cv,ev_const,negImage,sub_eq_add_neg]
    exact ev_swap W W (fun x y => r (y + -K x))
  rw [h_zero,h_zero,h_zero]
  rwa [ht,hf,hg] at hh

lemma compose_h (J K : G →+ G) (W : Dist G) (s : ℕ) :
    h s (J.comp K) W W + W.H ≤ h 0 J W W + h s K W W := by
  induction s generalizing G with
  | zero => exact compose_base _ _ _
  | succ s ih =>
    have ht := ih (liftMap J) (step K) (W.prod W)
    have he : h 0 (liftMap J) (W.prod W) (W.prod W) = 2*h 0 J W W := by
      change (bg (liftMap J) (W.prod W)).H = 2*(bg J W).H
      rw [bg_lift,H_prod,two_mul]
    rw [he,H_prod] at ht
    rw [h_succ,compose,h_succ s K]
    linarith only [ht]

end Projections.Dilate.Butter
