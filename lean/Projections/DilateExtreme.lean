import Projections.DilateCrude

namespace Projections.Dilate

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

/-! The supremum runs over all small abelian groups, so it also covers
the free coordinates left by a pivot in an arbitrarily large direct power. -/

def Ratios (m : Bool) (a b : ℤ) : Set ℝ :=
  {x | x = 0 ∨ ∃ (F : Type) (_ : AddCommGroup F) (P Q : Dist F),
    0 < D m P Q ∧ x = R a b P Q / D m P Q}

def best (m : Bool) (a b : ℤ) := sSup (Ratios m a b)

theorem ratios_bdd (m : Bool) (a b : ℤ) : BddAbove (Ratios m a b) := by
  let n := a.natAbs + b.natAbs
  have ha : a.natAbs < 2^n := lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_two_pow_self)
  have hb : b.natAbs < 2^n := lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_two_pow_self)
  refine ⟨1+12*n,?_⟩
  rintro x (rfl|⟨F,i,P,Q,h,rfl⟩)
  · positivity
  · exact (div_le_iff₀ h).mpr (crude m P Q ha hb)

theorem best_nn (m : Bool) (a b : ℤ) : 0 ≤ best m a b :=
  le_csSup (ratios_bdd _ _ _) (Or.inl rfl)

theorem best_spec (m : Bool) (a b : ℤ) (P Q : Dist G) :
    R a b P Q ≤ best m a b * D m P Q := by
  rcases (D_nonneg m P Q).eq_or_lt with h|h
  · let n := a.natAbs + b.natAbs
    have ha : a.natAbs < 2^n := lt_of_le_of_lt (Nat.le_add_right _ _) Nat.lt_two_pow_self
    have hb : b.natAbs < 2^n := lt_of_le_of_lt (Nat.le_add_left _ _) Nat.lt_two_pow_self
    have e := crude m P Q ha hb
    rwa [← h,mul_zero] at e ⊢
  · exact (div_le_iff₀ h).mp (le_csSup (ratios_bdd _ _ _)
      (Or.inr ⟨G,inferInstance,P,Q,h,rfl⟩))

/-- A nearly optimal pair for the prescribed pair of coefficients. -/
structure Near (m : Bool) (a b : ℤ) (P Q : Dist G) (ε : ℝ) : Prop where
  pos : 0 < D m P Q
  opt : (best m a b - ε)*D m P Q < R a b P Q

theorem near_exists {m : Bool} {a b : ℤ} {ε : ℝ} (he : 0 < ε)
    (hc : ε ≤ best m a b) :
    ∃ (F : Type) (_ : AddCommGroup F) (P Q : Dist F), Near m a b P Q ε := by
  have hu : best m a b - ε < sSup (Ratios m a b) := sub_lt_self _ he
  obtain ⟨x,hx,hl⟩ := exists_lt_of_lt_csSup (show (Ratios m a b).Nonempty from
    ⟨0, Or.inl rfl⟩) hu
  rcases hx with rfl|⟨F,i,P,Q,h,rfl⟩
  · linarith
  · exact ⟨F,i,P,Q,h,(lt_div_iff₀ h).mp hl⟩

end
end Projections.Dilate

