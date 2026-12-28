import Projections.DilateGibbsComplex

/-! # The characteristic function and the collision identity -/

noncomputable section
open Finset Real
namespace Projections.Dilate.Gibbs
open Projections.Dilate.Dist ExactShin
open scoped Classical

variable {α G : Type} [AddCommGroup G]


def collision (P : Dist α) := ∑ x ∈ P.raw.supp, (P.raw.w x)^2

lemma collision_pos (P : Dist α) : 0 < collision P := by
  have hn : P.raw.supp.Nonempty := by simpa using P.raw.image_nonempty id
  exact Finset.sum_pos (fun x hx => pow_pos (P.pos x hx) _) hn

lemma diff_zero (P : Dist G) : (diff P).raw.w 0 = collision P := by
  rw [←(diff P).ev_indic]
  simp only [diff,ev_map,ev_prod,sub_eq_zero]
  unfold ev FinProb.avg collision
  apply sum_congr rfl
  intro x hx
  simp [hx,sq]

namespace Pairing
variable {T : Type} [AddCommGroup T] (B : Pairing G T)

def phi (P : Dist G) (t : T) := ceval P (B.χ t)
def spec (P : Dist G) (t : T) := Complex.normSq (B.phi P t)

lemma admissible (P : Dist G) : Admissible (B.spec P) where
  zero := by rw [spec,phi,show B.χ 0 = fun _ => 1 from funext B.zero',ceval_const]; simp
  nonneg := fun _ => Complex.normSq_nonneg _
  le := fun t => by
    have hl := ceval_le P (t := B.χ t) (fun x _ => (B.norm t x).le)
    rw [spec,phi,Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) hl

lemma phi_neg (P : Dist G) (t : T) :
    B.phi P (-t) = starRingEnd ℂ (B.phi P t) := by
  rw [phi,phi,←ceval_conj]
  congr 1
  exact funext (B.neg' t)

lemma spec_neg (P : Dist G) (t : T) : B.spec P (-t) = B.spec P t := by
  rw [spec,B.phi_neg,Complex.normSq_conj,spec]

lemma phi_cv (P Q : Dist G) (t : T) :
    B.phi (P.cv Q) t = B.phi P t * B.phi Q t := by
  simp only [phi,ceval_cv,B.add,ceval_mul,ceval_mul']

lemma spec_cv (P Q : Dist G) (t : T) :
    B.spec (P.cv Q) t = B.spec P t * B.spec Q t := by
  rw [spec,B.phi_cv,Complex.normSq_mul,spec,spec]

lemma phi_sc (P : Dist G) (m : ℤ) (t : T) :
    B.phi (P.sc m) t = B.phi P (m • t) := by
  rw [phi,sc,ceval_map,phi]
  congr 1
  exact funext fun x => (B.zsmul t m x).symm

lemma spec_sc (P : Dist G) (m : ℤ) (t : T) :
    B.spec (P.sc m) t = B.spec P (m • t) := by
  rw [spec,B.phi_sc,spec]

lemma phi_diff (P : Dist G) (t : T) : B.phi (diff P) t = (B.spec P t : ℂ) := by
  simp only [phi,diff,ceval_map,ceval_prod,B.sub,ceval_mul,ceval_mul',ceval_conj]
  exact Complex.mul_conj _

variable [Fintype T]

theorem inversion (P : Dist G) :
    ∑ t, B.phi P t = (Fintype.card T : ℂ) * P.raw.w 0 := by
  unfold phi
  rw [ceval_sum,←ceval_atom P 0,←ceval_mul]
  congr 1
  funext x
  rw [B.ortho]
  split <;> simp

theorem parseval (P : Dist G) :
    mass (B.spec P) = (Fintype.card T : ℝ) * collision P := by
  have he := B.inversion (diff P)
  simp only [B.phi_diff,← Complex.ofReal_sum,diff_zero] at he
  exact Complex.ofReal_injective (by simpa [mass,Complex.ofReal_mul] using he)

end Pairing

end Projections.Dilate.Gibbs
