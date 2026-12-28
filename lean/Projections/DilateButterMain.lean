import Projections.DilateButterIteration

/-! # Bounded remainder for a Hadamard block and its square -/
noncomputable section
namespace Projections.Dilate.Butter
open ExactShin Real Projections.Dilate.Dist Projections.Dilate.Split Projections.Dilate.Had
open scoped Classical
variable {G : Type} [AddCommGroup G]

theorem optimal (t : ℕ) : best t ≤ (t:ℝ)+92 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_contra! hc
    have hp : 24 ≤ best t := by linarith [Nat.cast_nonneg (α:=ℝ) t]
    obtain ⟨F,_,W,hs,ho⟩ := symmetric_near hp
    rw [h_repeat] at ho
    have hw : Record W t := by
      refine ⟨by linarith only [hc],fun s hst => ?_,hs,ho⟩
      linarith only [hc,ih s hst]
    have he := mul_le_mul_of_nonneg_right hc.le (d_nonneg W W)
    linarith only [hw.opt,hw.full,he]

theorem square_base (J : G →+ G) (P Q : Dist G) :
    (P.cv (negImage Q (J.comp J))).H + Q.H ≤ h 0 J P Q + h 0 J Q Q := by
  let t (z : G × G) := z.1-J (J z.2)
  let f (z : (G × G) × G) := z.1.1-J z.2
  let g (z : (G × G) × G) := z.2-J z.1.2
  have hh := two_channels (P.prod Q) Q t f g (by
    intro x y hf hg
    have he (z) : t z.1 = f z + J (g z) := by
      unfold t f g
      rw [map_sub]
      abel
    rw [he x,he y,hf,hg]) (by intro _ _ _ _ e; exact sub_left_inj.mp e)
  have ht : (P.prod Q).map t = P.cv (negImage Q (J.comp J)) := by
    ext r
    simp only [t,ev_map,ev_prod,ev_cv,negImage,sub_eq_add_neg,AddMonoidHom.comp_apply]
  have hf : ((P.prod Q).prod Q).map f = P.cv (negImage Q J) := by
    ext r
    simp only [f,ev_map,ev_prod,ev_cv,ev_const,negImage,sub_eq_add_neg]
  have hg : ((P.prod Q).prod Q).map g = Q.cv (negImage Q J) := by
    ext r
    simp only [g,ev_map,ev_prod,ev_cv,ev_const,negImage,sub_eq_add_neg]
    exact ev_swap Q Q (fun x y => r (y + -J x))
  rw [h_zero,h_zero]
  rwa [ht,hf,hg] at hh

lemma square (J : G →+ G) (P Q : Dist G) (s : ℕ) :
    (P.cv (negImage Q (scaled J s))).H + Q.H ≤ h s J P Q + h s J Q Q := by
  induction s generalizing G with
  | zero => rw [scaled,pow_zero,one_smul]; exact square_base J P Q
  | succ s ih =>
    have hh := ih (step J) (P.prod P) (Q.prod Q)
    have he : negImage (Q.prod Q) (scaled (step J) s) =
        (negImage Q (scaled J (s+1))).prod (negImage Q (scaled J (s+1))) := by
      unfold negImage
      rw [← prod_map]
      simp only [step_scale,Prod.neg_mk]
    rw [he,cv_prod,H_prod,H_prod] at hh
    rw [h_succ,h_succ]
    linarith only [hh]

lemma by_test (P Q : Dist G) (s : ℕ) :
    (P.cv (Q.sc (-(2:ℤ)^s))).H ≤ M P Q + 2*test s P Q + 4*d P Q := by
  let J := AddMonoidHom.id G
  have he : negImage Q (scaled J s) = Q.sc (-(2:ℤ)^s) := by
    simp only [J,negImage,scaled,sc,AddMonoidHom.smul_apply,AddMonoidHom.comp_apply,
      AddMonoidHom.id_apply,neg_smul]
  have hh := square J P Q s
  rw [he] at hh
  have ht := h_channel s J Q Q Q P
  have hu := mixed_le Q P
  rw [d_comm,M_comm] at hu
  have hw := self_le Q P
  rw [d_comm,self] at hw
  unfold test M at *
  linarith only [hu,hw,ht,hh]

end Projections.Dilate.Butter
