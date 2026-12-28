import Projections.DilateButterBase

/-! # Replacing both inputs costs a single pair of difference entropies -/
noncomputable section
namespace Projections.Dilate.Butter
open ExactShin Real Projections.Dilate.Dist Projections.Dilate.Split Projections.Dilate.Had
open scoped Classical
variable {G : Type} [AddCommGroup G]

lemma linear_channel (P Q W : Dist G) (J : G →+ G) :
    (W.cv (negImage P J)).H + Q.H ≤ (W.cv (negImage Q J)).H +
      (P.cv (Q.sc (-1))).H := by
  let t (x : G × G) := x.1 - J x.2
  let f (z : (G × G) × G) := z.1.1 - J z.2
  let g (z : (G × G) × G) := z.1.2 - z.2
  have hh := two_channels (W.prod P) Q t f g (by
    intro x y hf hg
    have he (z) : t z.1 = f z - J (g z) := by
      unfold t f g
      rw [map_sub]
      abel
    rw [he x,he y,hf,hg]) (by intro _ _ _ _ h; exact sub_right_inj.mp h)
  have ht : (W.prod P).map t = W.cv (negImage P J) := by
    ext r
    simp only [t,ev_map,ev_prod,ev_cv,negImage,sub_eq_add_neg]
  have hf : ((W.prod P).prod Q).map f = W.cv (negImage Q J) := by
    ext r
    simp only [f,ev_map,ev_prod,ev_cv,ev_const,negImage,sub_eq_add_neg]
  have hg : ((W.prod P).prod Q).map g = P.cv (Q.sc (-1)) := by
    ext r
    simp only [g,ev_map,ev_prod,ev_cv,ev_sc,ev_const,neg_one_smul,sub_eq_add_neg]
  rwa [ht,hf,hg] at hh

theorem h_channel (s : ℕ) (J : G →+ G) (P Q X Y : Dist G) :
    h s J P Q + X.H + Y.H ≤ h s J X Y +
       (P.cv (X.sc (-1))).H + (Q.cv (Y.sc (-1))).H := by
  induction s generalizing G with
  | zero =>
    have hl := channel P X (negImage Q J) 1
    rw [sc_one,sc_one] at hl
    rw [h_zero,h_zero]
    linarith only [hl,linear_channel Q Y X J]
  | succ s ih =>
    have h₀ := ih (step J) (P.prod P) (Q.prod Q) (X.prod X) (Y.prod Y)
    simp only [sc_prod,cv_prod,H_prod] at h₀
    rw [h_succ,h_succ]
    linarith only [h₀]

theorem test_replace (s : ℕ) (P Q X Y : Dist G) :
    test s P Q + M P Q + M X Y ≤ test s X Y +
       (P.cv (X.sc (-1))).H + (Q.cv (Y.sc (-1))).H := by
  unfold test M
  linarith only [h_channel s (AddMonoidHom.id G) P Q X Y,
    h_channel s (AddMonoidHom.id G) Q P Y X]

end Projections.Dilate.Butter
