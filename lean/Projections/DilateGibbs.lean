import Projections.DilateGibbsCard

/-! # Bidirectional Fourier transfer for sums of integer dilates

A single frequency law works simultaneously for every integer coefficient list.
For a cyclic group of positive order n use `Pairing.cyclic n`.
-/

noncomputable section
open Finset Real
namespace Projections.Dilate.Gibbs
open Projections.Dilate.Dist ExactShin
open scoped Classical

variable {α G : Type} [AddCommGroup G]


namespace Pairing
variable {T : Type} [AddCommGroup T] (B : Pairing G T)

variable [Fintype G] [Fintype T]
include B

theorem support (A : Finset G) (hA : A.Nonempty) :
    let P := Dist.uniform A hA
    ∃ Q : Dist T, d Q Q ≤ 24*spread A ∧ ∀ w : List ℤ,
      log (Many.roll P (point 0) w).raw.supp.card ≤
        P.H + (24+25*(w.length : ℝ))*spread A + loss w.get Q ∧
      log (trans w.get P).raw.supp.card - (w.length : ℝ)*P.H ≤
        (25+49*(w.length : ℝ))*spread A + ((Many.roll Q Q w).H-Q.H) := by
  obtain ⟨Q,hd,he⟩ := B.both A hA
  have h := d_uniform A hA
  refine ⟨Q,hd.trans (mul_le_mul_of_nonneg_left h (by norm_num)),?_⟩
  intro w
  obtain ⟨h₁,h₂⟩ := he _ w.get
  rw [primal_roll,Fintype.card_fin] at h₁
  rw [primal_base,Fintype.card_fin] at h₂
  have ht := trans_card A hA w.get
  simp only [Fintype.card_fin] at ht
  have hm := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ w.length by positivity)
  constructor
  · linarith only [h₁,roll_card A hA w,h,hm]
  · linarith only [h₂,ht,h,hm]

omit B [Fintype G] [Fintype T] in
lemma H_support (P : Dist α) : P.H ≤ log P.raw.supp.card :=
  ent_bound P.raw id P.raw.supp _ (fun _ hx => hx) le_rfl

theorem entropies (A : Finset G) (hA : A.Nonempty) :
    let P := Dist.uniform A hA
    ∃ Q : Dist T, d Q Q ≤ 24*spread A ∧ ∀ w : List ℤ,
      (Many.roll P (point 0) w).H ≤
        P.H + (24+25*(w.length : ℝ))*spread A + loss w.get Q ∧
      loss w.get P ≤ (25+49*(w.length : ℝ))*spread A + ((Many.roll Q Q w).H-Q.H) := by
  obtain ⟨Q,hd,he⟩ := B.support A hA
  refine ⟨Q,hd,fun w => ⟨(H_support _).trans (he w).1,?_⟩⟩
  rw [loss,Fintype.card_fin]
  exact (sub_le_sub (H_support _) le_rfl).trans (he w).2

end Pairing

end Projections.Dilate.Gibbs
