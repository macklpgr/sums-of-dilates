import Projections.DilateGibbsPairing

/-! # Expectation against a complex-valued test -/

noncomputable section
open Finset Real
namespace Projections.Dilate.Gibbs
open Projections.Dilate.Dist ExactShin
open scoped Classical

variable {α G : Type} [AddCommGroup G]

variable {β : Type}

def ceval (P : Dist α) (t : α → ℂ) := ∑ x ∈ P.raw.supp, (P.raw.w x : ℂ) * t x

lemma ceval_const (P : Dist α) (z : ℂ) : ceval P (fun _ => z) = z := by
  rw [ceval,←sum_mul,←Complex.ofReal_sum,P.raw.total,Complex.ofReal_one,one_mul]

lemma ceval_point (x : α) (t : α → ℂ) : ceval (point x) t = t x := by simp [ceval,point]

lemma ceval_map (P : Dist α) (f : α → β) (t : β → ℂ) :
    ceval (P.map f) t = ceval P (fun x => t (f x)) := by
  simp only [ceval,Dist.map,FinProb.push,Complex.ofReal_sum,Finset.sum_mul,Finset.sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  simp [apply_ite Complex.ofReal,ite_mul,mem_image_of_mem f hx]

lemma ceval_prod (P : Dist α) (Q : Dist β) (t : α × β → ℂ) :
    ceval (P.prod Q) t = ceval P (fun x => ceval Q (fun y => t (x,y))) := by
  simp only [ceval,Dist.prod,Finset.sum_product,Finset.mul_sum,Complex.ofReal_mul,mul_assoc]

lemma ceval_mul (P : Dist α) (c : ℂ) (t : α → ℂ) :
    ceval P (fun x => c*t x) = c * ceval P t := by
  simp only [ceval,Finset.mul_sum,mul_left_comm]

lemma ceval_mul' (P : Dist α) (t : α → ℂ) (c : ℂ) :
    ceval P (fun x => t x*c) = ceval P t * c := by
  simp only [ceval,Finset.sum_mul,mul_assoc]

lemma ceval_conj (P : Dist α) (t : α → ℂ) :
    ceval P (fun x => starRingEnd ℂ (t x)) = starRingEnd ℂ (ceval P t) := by
  simp only [ceval,map_sum,map_mul,Complex.conj_ofReal]

lemma ceval_le (P : Dist α) {t : α → ℂ} (h : ∀ x ∈ P.raw.supp, ‖t x‖ ≤ 1) :
    ‖ceval P t‖ ≤ 1 := by
  apply le_trans (norm_sum_le _ _)
  apply le_trans _ P.raw.total.le
  apply sum_le_sum
  intro x hx
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (P.raw.nonneg x)]
  exact mul_le_of_le_one_right (P.raw.nonneg _) (h x hx)

lemma ceval_sum {ι : Type} (P : Dist α) (s : Finset ι) (t : ι → α → ℂ) :
    ∑ i ∈ s, ceval P (t i) = ceval P (fun x => ∑ i ∈ s, t i x) := by
  simp only [ceval,mul_sum]
  rw [sum_comm]

lemma ceval_atom (P : Dist α) [DecidableEq α] (x : α) :
    ceval P (fun y => if y = x then 1 else 0) = (P.raw.w x : ℂ) := by
  by_cases hx : x ∈ P.raw.supp
  · simp [ceval,hx]
  · simp [ceval,hx,P.raw.outside x hx]

lemma ceval_cv (P Q : Dist G) (t : G → ℂ) :
    ceval (P.cv Q) t = ceval P (fun x => ceval Q (fun y => t (x+y))) := by
  rw [cv,ceval_map,ceval_prod]

end Projections.Dilate.Gibbs
