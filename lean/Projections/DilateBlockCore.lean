import Projections.DilateBase

/-! # Recovering an output and the auxiliary noise from two observations -/

namespace Projections.Dilate

open ExactShin

variable {Ω α β γ δ : Type}

/-- The observations determine the output. Given the input, they also determine
the entire sample, including the auxiliary noise. -/
theorem two_observations (P : FinProb Ω) (x : Ω → α) (t : Ω → β)
    (f : Ω → γ) (g : Ω → δ)
    (ht : ∀ i j, x i = x j → t i = t j)
    (hout : ∀ i j, f i = f j → g i = g j → t i = t j)
    (hin : ∀ i j, x i = x j → f i = f j → g i = g j → i = j) :
    ent P t + ent P id ≤ ent P f + ent P g + ent P x := by
  have h₁ : Factors P t x := fun i _ j _ h => ht i j h
  have h₂ : Factors P t (Cross.pair f g) := by
    intro i _ j _ h
    exact hout i j (congrArg Prod.fst h) (congrArg Prod.snd h)
  have h₃ : Factors P id (fun i => (x i, Cross.pair f g i)) := by
    intro i _ j _ h
    exact hin i j (congrArg Prod.fst h)
      (congrArg (fun z => z.2.1) h) (congrArg (fun z => z.2.2) h)
  linarith only [ent_submod h₁ h₂, ent_le_of_factor h₃, Cross.subadd P f g]

/-- Signed base-B division, truncating toward zero. -/
theorem split_digit {a : ℤ} {B l : ℕ} (hB : 1 ≤ B) (ha : a.natAbs < B ^ (l + 1)) :
    ∃ e a' : ℤ, e.natAbs < B ∧ a'.natAbs < B ^ l ∧ a = e + (B:ℤ) * a' := by
  refine ⟨a.tmod B, a.tdiv B, ?_, ?_, (Int.tmod_add_mul_tdiv _ _).symm⟩
  · rw [Int.natAbs_tmod, Int.natAbs_natCast]
    exact Nat.mod_lt _ hB
  · rw [Int.natAbs_tdiv, Int.natAbs_natCast]
    apply (Nat.div_lt_iff_lt_mul hB).2
    rwa [pow_succ] at ha

end Projections.Dilate
