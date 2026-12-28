import Projections.DilateButterChannel

/-! # The optimal normalized entropy increment for a binary Hadamard transform -/
noncomputable section
namespace Projections.Dilate.Butter
open ExactShin Real Projections.Dilate.Dist Projections.Dilate.Split Projections.Dilate.Had
open scoped Classical
variable {G : Type} [AddCommGroup G]

theorem h_upper (s : ℕ) (J : G →+ G) (W : Dist G) (hs : W.sc (-1) = W) :
    h s J W W ≤ (W.cv (negImage (W.rep (2^s)) J)).H := by
  induction s generalizing G with
  | zero => rw [h_zero,pow_zero,rep_one]
  | succ s ih =>
    have he := ih (step J) (W.prod W) (prod_sym hs)
    rw [prod_rep] at he
    have hv : (W.rep (2^s)).sc (-1) = W.rep (2^s) := by rw [sc_rep,hs]
    rw [h_succ,pow_succ,Nat.mul_two,rep_add]
    linarith only [he,step_bound W (W.rep (2^s)) J hv]

lemma h_add (s : ℕ) (J : G →+ G) (P Q : Dist G) :
    h s J P Q ≤ h s J (P.cv Q) (P.cv Q) := by
  simpa only [cv_comm Q P] using h_enlarge s J P Q Q P

lemma h_noise (s : ℕ) (J : G →+ G) (P Q : Dist G) :
    h s J P Q ≤ h s J (noise P Q) (noise P Q) := by
  apply (h_add s J P Q).trans
  exact h_enlarge _ _ _ _ _ _

lemma test_upper (s : ℕ) (P Q : Dist G) :
    test s P Q ≤ (1+10*((2^s+1:ℕ):ℝ))*d P Q := by
  let J := AddMonoidHom.id G
  have hu := h_upper s J (noise P Q) (noise_neg P Q)
  have he : negImage ((noise P Q).rep (2^s)) J = Z P Q (2^s) := by
    simpa only [negImage,J,Z,sc,AddMonoidHom.id_apply,neg_smul,one_smul] using Z_neg P Q (2^s)
  rw [he,cv_comm] at hu
  have ht : (Z P Q (2^s)).cv (noise P Q) = Z P Q (2^s+1) := rfl
  rw [ht] at hu
  have hq := h_noise s J Q P
  rw [show noise Q P = noise P Q by rw [noise,cv_comm Q P,noise]] at hq
  unfold test
  linarith only [hu,hq,h_noise s J P Q,init_noise P Q (2^s+1)]

def ratios (t : ℕ) : Set ℝ :=
  {x | x = 0 ∨ ∃ (F : Type) (_ : AddCommGroup F) (P Q : Dist F),
    0 < d P Q ∧ x = test t P Q / d P Q}

def best (t : ℕ) := sSup (ratios t)

lemma bounded (s : ℕ) : BddAbove (ratios s) := by
  refine ⟨1+10*((2^s+1:ℕ):ℝ),?_⟩
  rintro x (rfl|⟨F,i,P,Q,h,rfl⟩)
  · positivity
  · exact (div_le_iff₀ h).mpr (test_upper s P Q)

theorem test_spec (s : ℕ) (P Q : Dist G) : test s P Q ≤ best s * d P Q := by
  rcases (d_nonneg P Q).eq_or_lt with hh|hh
  · have he := test_upper s P Q
    rwa [← hh,mul_zero] at he ⊢
  exact (div_le_iff₀ hh).mp (le_csSup (bounded s) (Or.inr ⟨G,inferInstance,P,Q,hh,rfl⟩))

theorem near {s : ℕ} (hs : 1 ≤ best s) :
    ∃ (F : Type) (_ : AddCommGroup F) (P Q : Dist F),
      0 < d P Q ∧ (best s - 1)* d P Q < test s P Q := by
  have he : best s - 1 < sSup (ratios s) := sub_lt_self _ zero_lt_one
  obtain ⟨x,hx,hl⟩ := exists_lt_of_lt_csSup (show (ratios s).Nonempty from
    ⟨0,Or.inl rfl⟩) he
  rcases hx with rfl|⟨F,i,P,Q,h,rfl⟩
  · linarith
  exact ⟨F,i,P,Q,h,(lt_div_iff₀ h).mp hl⟩

end Projections.Dilate.Butter
