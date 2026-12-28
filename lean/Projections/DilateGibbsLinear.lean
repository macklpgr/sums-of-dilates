import Projections.DilateGibbsPower

/-! # Simultaneous transfer for a linear form and its transpose -/

noncomputable section
open Finset Real
namespace Projections.Dilate.Gibbs
open Projections.Dilate.Dist ExactShin
open scoped Classical

variable {α G : Type} [AddCommGroup G]


namespace Pairing
variable {T : Type} [AddCommGroup T] (B : Pairing G T)

variable {ι : Type} [Fintype ι] [Fintype T]

lemma image_bound (P : Dist G) (Q : Dist T) (a : ι → ℤ)
    (hq : ∀ t ∈ Q.raw.supp, 0 < B.spec P t) :
    -log (collision (primal a P)) ≤ log (Fintype.card T) - Q.H + loss a Q +
      (Fintype.card ι : ℝ) * Q.ev (potential (B.spec P)) := by
  have he := (B.lin_adjoint a).transfer (iid ι P) (point 0) (iid ι Q) Q
    (B.spec_iid_pos P Q hq) (fun y _ => by rw [B.spec_point]; exact one_pos)
  rw [cv_zero,B.potential_point,B.potential_iid P Q hq,iid_H,add_zero] at he
  exact he

lemma trans_bound (P : Dist G) (Q : Dist T) (a : ι → ℤ)
    (hq : ∀ t ∈ Q.raw.supp, 0 < B.spec P t) :
    -log (collision (trans a P)) ≤ (Fintype.card ι : ℝ)*(log (Fintype.card T)-Q.H) +
      ((Q.cv (primal a Q)).H-Q.H) + (1+Fintype.card ι)*Q.ev (potential (B.spec P)) := by
  have he := (B.trans_adjoint a).transfer P (iid ι P) Q (iid ι Q)
    hq (B.spec_iid_pos P Q hq)
  rw [B.potential_iid P Q hq,iid_H,Fintype.card_fun,Nat.cast_pow,log_pow,
    cv_comm _ Q] at he
  unfold trans primal
  linarith only [he]

include B in
theorem both [Fintype G] (A : Finset G) (hA : A.Nonempty) :
    let P := Dist.uniform A hA
    ∃ Q : Dist T, d Q Q ≤ 24*d P P ∧ ∀ (ι : Type) [Fintype ι] (a : ι → ℤ),
      -log (collision (primal a P)) ≤
        P.H + 24*(1+Fintype.card ι)*d P P + loss a Q ∧
      -log (collision (trans a P)) - (Fintype.card ι : ℝ)*P.H ≤
        24*(1+2*(Fintype.card ι : ℝ))*d P P + ((Q.cv (primal a Q)).H-Q.H) := by
  let P := Dist.uniform A hA
  obtain ⟨Q,hq,hd,hv,hh⟩ := B.dual_uniform A hA
  obtain ⟨hl,_⟩ := abs_le.mp hh
  refine ⟨Q,hd,?_⟩
  intro ι _ a
  have hn : (0 : ℝ) ≤ Fintype.card ι := by positivity
  have h₁ := mul_le_mul_of_nonneg_left hv hn
  have h₂ := mul_le_mul_of_nonneg_left hl hn
  constructor
  · linarith only [B.image_bound P Q a hq,hl,h₁]
  · linarith only [B.trans_bound P Q a hq,h₂,hv,h₁]

end Pairing

end Projections.Dilate.Gibbs
