import Projections.DilateGibbsIID

/-! # Translation can only reduce the total spectral overlap -/

noncomputable section
open Finset Real
namespace Projections.Dilate.Gibbs
open Projections.Dilate.Dist ExactShin
open scoped Classical

variable {α G : Type} [AddCommGroup G]


namespace Pairing
variable {T H L : Type} [AddCommGroup T] [AddCommGroup H] [AddCommGroup L]
variable (B : Pairing G T) (C : Pairing H L) (F : G → H) (D : L → T)


def Adjoint := ∀ (t : L) (x : G), C.χ t (F x) = B.χ (D t) x

variable {B C F D}

lemma Adjoint.phi (h : B.Adjoint C F D) (X : Dist G) (t : L) :
    C.phi (X.map F) t = B.phi X (D t) := by
  rw [Pairing.phi,Pairing.phi,ceval_map]
  exact congrArg (ceval X) (funext (h t))

lemma Adjoint.spec (h : B.Adjoint C F D) (X : Dist G) (t : L) :
    C.spec (X.map F) t = B.spec X (D t) := by
  rw [Pairing.spec,h.phi,Pairing.spec]

lemma Adjoint.phase (h : B.Adjoint C F D) (X : Dist G) (Y : Dist H) (t : L) (c : T) :
    ((B.spec X (D t-c)*C.spec Y t : ℝ) : ℂ) =
      ceval ((diff X).prod (diff Y)) (fun z =>
      C.χ t (F z.1+z.2) * B.χ (-c) z.1) := by
  simp only [Complex.ofReal_mul,←B.phi_diff,←C.phi_diff,ceval_prod,C.add,h t]
  simp only [ceval_mul',ceval_mul]
  rw [Pairing.phi,Pairing.phi,sub_eq_add_neg]
  simp only [ceval,mul_sum,sum_mul,B.add']
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

variable [Fintype L]

lemma Adjoint.shift_eq (h : B.Adjoint C F D) (X : Dist G) (Y : Dist H) (c : T) :
    ((∑ t, B.spec X (D t-c)*C.spec Y t : ℝ) : ℂ) =
      ceval ((diff X).prod (diff Y)) (fun z =>
      (if F z.1+z.2 = 0 then (Fintype.card L : ℂ) else 0) * B.χ (-c) z.1) := by
  rw [Complex.ofReal_sum]
  simp_rw [h.phase]
  rw [ceval_sum]
  congr 1
  funext z
  rw [←sum_mul,C.ortho]

theorem Adjoint.shift_le (h : B.Adjoint C F D) (X : Dist G) (Y : Dist H) (c : T) :
    ∑ t, B.spec X (D t-c)*C.spec Y t ≤ mass (C.spec ((X.map F).cv Y)) := by
  have hz : mass (C.spec ((X.map F).cv Y)) = ∑ t, B.spec X (D t-0)*C.spec Y t := by
    simp only [mass,C.spec_cv,h.spec,sub_zero]
  have hh := h.shift_eq X Y 0
  rw [←hz] at hh
  simp only [neg_zero,B.zero',mul_one] at hh
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs,← Complex.norm_real,h.shift_eq X Y c]
  apply le_trans (norm_sum_le _ _)
  apply le_of_eq
  apply Complex.ofReal_injective
  rw [hh,Complex.ofReal_sum]
  unfold ceval
  apply sum_congr rfl
  intro z _
  rw [norm_mul,norm_mul,B.norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (((diff X).prod (diff Y)).raw.nonneg _)]
  by_cases he : F z.1 + z.2 = 0 <;> simp [he]

end Pairing

end Projections.Dilate.Gibbs
