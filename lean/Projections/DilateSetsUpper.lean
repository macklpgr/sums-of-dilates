import Projections.DilateSetsTriple

/-! # Set estimates from an entropy bound at the swapped coefficient pair -/
noncomputable section
namespace Projections.Dilate
open ExactShin Real Finset Projections.Dilate.Dist
open scoped Classical
variable {G : Type} [AddCommGroup G]

theorem log_card_dilates {a b : ℤ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ P Q : Dist G, ((P.sc b).cv (Q.sc a)).H ≤ M P Q + C * D true P Q)
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    Real.log (dilates a b A B).card ≤
      (Real.log A.card + Real.log B.card)/2 + (C+2)*
      (Real.log (dilates 1 1 A B).card - (Real.log A.card+Real.log B.card)/2) := by
  have ht := h (Dist.uniform A hA) (Dist.uniform B hB)
  rw [M_uniform] at ht
  have hh := mul_le_mul_of_nonneg_left (D_uniform hA hB) hC
  linarith only [ht,hh,triple_count a b hA hB]

theorem card_dilates {a b : ℤ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ P Q : Dist G, ((P.sc b).cv (Q.sc a)).H ≤ M P Q + C * D true P Q)
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    let N := Real.sqrt ((A.card:ℝ) * B.card)
    let K := (dilates 1 1 A B).card / N
    ((dilates a b A B).card:ℝ) ≤ N * K^(C+2) := by
  have ha : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
  have hb : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hB
  have hd (a b : ℤ) : (0:ℝ) < (dilates a b A B).card :=
    by exact_mod_cast card_pos.mpr (dilates_nonempty hA hB _ _)
  dsimp only
  have hn := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hk := div_pos (hd 1 1) hn
  apply (log_le_log_iff (hd a b) (mul_pos hn (Real.rpow_pos_of_pos hk _))).mp
  rw [log_mul hn.ne' (Real.rpow_pos_of_pos hk _).ne',log_rpow hk,log_div (hd 1 1).ne' hn.ne',
    Real.log_sqrt (mul_nonneg ha.le hb.le), log_mul ha.ne' hb.ne']
  exact log_card_dilates hC h hA hB

end Projections.Dilate
