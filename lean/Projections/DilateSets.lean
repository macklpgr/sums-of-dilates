import Projections.DilateSetsInterval

/-! # Necessary coefficients, using all primitive integer pairs -/
noncomputable section
namespace Projections.Dilate
open ExactShin Real Finset Projections.Dilate.Dist
open scoped Classical
variable {G : Type} [AddCommGroup G]

theorem interval_forces {a b : ℤ} {H : ℕ} {T : ℝ} (hh : 2 ≤ H)
    (hc : Nat.Coprime a.natAbs b.natAbs) (hH : max a.natAbs b.natAbs = H)
    (h : ∀ (A : Finset ℤ), A.Nonempty →
      log (dilates a b A A).card ≤ log A.card + T*(log (dilates 1 1 A A).card - log A.card)) :
    log H / log 2 ≤ log H / (log (2*(H:ℝ)-1) - log H) ∧
      log H / (log (2*(H:ℝ)-1) - log H) ≤ T := by
  have h₀ : (1:ℝ) < H := by exact_mod_cast (show 1 < H from hh)
  have h₁ : 0 < (H:ℝ) := zero_lt_one.trans h₀
  have h₂ : log (H:ℝ) < log (2*(H:ℝ)-1) := log_lt_log h₁ (by linarith)
  have h₃ := sub_pos.mpr h₂
  have h₄ : log (2*(H:ℝ)-1) ≤ log 2 + log H := by
    rw [← log_mul (by norm_num) h₁.ne']
    exact log_le_log (by linarith) (by linarith)
  refine ⟨div_le_div_of_nonneg_left (log_pos h₀).le h₃ (by linarith),?_⟩
  have ht := h _ (interval_nonempty (H:=H) (by omega))
  rw [interval_image hc hH,interval_sum (by omega),card_interval,card_interval,
    Nat.cast_pow,log_pow,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at ht
  apply (div_le_iff₀ h₃).mpr
  linarith only [ht]

theorem cardinality_lower {a b : ℤ} {H : ℕ} {T : ℝ} (hh : 2 ≤ H)
    (hc : Nat.Coprime a.natAbs b.natAbs) (hH : max a.natAbs b.natAbs = H)
    (h : ∀ (A : Finset ℤ), A.Nonempty →
      log (dilates a b A A).card ≤ log A.card + T*(log (dilates 1 1 A A).card - log A.card)) :
    log H / log 2 ≤ T :=
  (interval_forces hh hc hH h).1.trans (interval_forces hh hc hH h).2

theorem cost_lower {a b : ℤ} {H : ℕ} {C : ℝ} (hh : 2 ≤ H)
    (hc : Nat.Coprime a.natAbs b.natAbs) (hH : max a.natAbs b.natAbs = H)
    (hC : 0 ≤ C) (h : ∀ P Q : Dist ℤ, ((P.sc b).cv (Q.sc a)).H ≤ M P Q + C * D true P Q) :
    log H / log 2 ≤ C+2 := by
  apply cardinality_lower hh hc hH
  intro A hA
  simpa only [add_self_div_two] using log_card_dilates hC h hA hA

theorem one_height {H : ℕ} {T : ℝ} (hh : 2 ≤ H)
    (h : ∀ (A : Finset ℤ), A.Nonempty →
      log (dilates 1 H A A).card ≤ log A.card + T*(log (dilates 1 1 A A).card - log A.card)) :
    log H / log 2 ≤ T :=
  cardinality_lower hh (by simp) (by simp; omega) h

end Projections.Dilate
