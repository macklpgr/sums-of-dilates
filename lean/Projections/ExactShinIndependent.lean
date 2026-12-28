import Projections.ExactShinCrossBridge

/-! # Entropic sum and difference comparison, including independent non-iid inputs -/

namespace Projections.ExactShin

noncomputable section
universe u
variable {Ω G : Type u} [AddCommGroup G] (P : FinProb Ω) (X Y : Ω → G)

open Cross

theorem difference_comparison :
    ent P (fun i => X i - Y i) ≤
      2 * ent P (fun i => X i + Y i) - (ent P X + ent P Y) / 2 +
        5 * (ent P X + ent P Y - ent P (fun i => (X i,Y i))) := by
  obtain ⟨R,h⟩ := exists_cond_copy P X
  have e (i) (hi : i ∈ R.supp) : X i.2 = X i.1 := (h.mem i hi).2.2
  have ht := second R (X ∘ Prod.fst) (Y ∘ Prod.fst) (Y ∘ Prod.snd)
  have hs : ent R (three (X ∘ Prod.fst) (Y ∘ Prod.fst) (Y ∘ Prod.snd)) =
      2 * ent P (fun i => (X i, Y i)) - ent P X := by
    have hci := h.ci (f := pair X Y) (g := pair X Y)
      (fun _ _ _ _ he => (Prod.mk.inj he).1)
      (fun _ _ _ _ he => (Prod.mk.inj he).1)
    rw [sub_eq_zero,← two_mul] at hci
    refine Eq.trans ?_ hci.symm
    apply ent_eq_of_equiv
    intro i hi j hj
    simp only [three,pair,Prod.mk.injEq,Function.comp_apply,e i hi,e j hj]
    tauto
  have hr {α : Type u} (f : G → G → α) :
      ent R (fun i => f (X i.1) (Y i.2)) = ent P (fun i => f (X i) (Y i)) := by
    refine (Cross.congr R (b := fun i => f (X i.2) (Y i.2)) ?_).trans
      (h.entR (fun i => f (X i) (Y i)))
    intro i hi
    rw [e i hi]
  rw [hs] at ht
  unfold pair Function.comp at ht
  dsimp only [Pi.add_def,Pi.sub_def] at ht
  rw [hr (· + ·),hr (· - ·),hr Prod.mk,h.entL X,h.entL Y,h.entR Y,
    h.entL (fun i => X i+Y i),h.entL (fun i => X i-Y i),h.entL (fun i => (X i,Y i))] at ht
  linarith

theorem independent_difference_of_entropy
    (h : ent P (fun i => (X i,Y i)) = ent P X + ent P Y) :
    ent P (fun i => X i - Y i) ≤
      2 * ent P (fun i => X i + Y i) - (ent P X + ent P Y) / 2 := by
  linarith [difference_comparison P X Y]

theorem independent_difference
    (h : ∀ x y, P.push (fun i => (X i, Y i)) (x,y) = P.push X x * P.push Y y) :
    ent P (fun i => X i - Y i) ≤
      2 * ent P (fun i => X i + Y i) - (ent P X + ent P Y) / 2 := by
  apply independent_difference_of_entropy
  rw [ent_avg,ent_avg,ent_avg,← P.avg_add]
  have hh (i) (hi : i ∈ P.supp) (hp : 0 < P.w i) :
      -Real.log (P.push (fun j => (X j,Y j)) (X i,Y i)) =
      -Real.log (P.push X (X i)) + -Real.log (P.push Y (Y i)) := by
    rw [h,Real.log_mul (P.push_pos _ _ hi hp).ne' (P.push_pos _ _ hi hp).ne']
    ring
  exact le_antisymm (P.avg_mono fun i hi hp => (hh i hi hp).le)
    (P.avg_mono fun i hi hp => (hh i hi hp).ge)

/-- The fixed-weight conjecture at the difference target under low dependence. -/
theorem low_dependence_difference
    (h : 6 * (ent P X + ent P Y - ent P (fun i => (X i,Y i))) ≤
      ent P (fun i => X i + Y i) - (ent P X + ent P Y) / 2) :
    Real.log (4/3) / Real.log 4 *
      (ent P (fun i => X i + Y i) + ent P (fun i => X i - Y i) -
        ent P (fun i => (X i,Y i))) ≤
    2/3 * (ent P X + ent P Y + ent P (fun i => X i + Y i)) -
      ent P (fun i => (X i,Y i)) := by
  have hp : 0 ≤ Real.log (4/3) / Real.log 4 :=
    div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  have hq : Real.log (4/3) / Real.log 4 ≤ 5/24 := by
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]
    have hpow := Real.log_le_log (show 0 < (4/3:ℝ)^24 by positivity)
      (show (4/3:ℝ)^24 ≤ 4^5 by norm_num)
    rw [Real.log_pow,Real.log_pow] at hpow
    norm_num at hpow
    linarith
  have hi : ent P (fun i => (X i,Y i)) ≤ ent P X + ent P Y := subadd P X Y
  let D := ent P (fun i => X i+Y i) - (ent P X + ent P Y)/2
  let I := ent P X + ent P Y - ent P (fun i => (X i,Y i))
  have h₀ : 0 ≤ 3*D + 6*I := by unfold D I; linarith
  apply le_trans (b := 5/24 * (3*D + 6*I))
  · apply le_trans _ (mul_le_mul_of_nonneg_right hq h₀)
    apply mul_le_mul_of_nonneg_left _ hp
    unfold D I
    linarith [difference_comparison P X Y]
  · unfold D I
    linarith

end
end Projections.ExactShin
