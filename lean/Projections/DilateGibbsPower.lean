import Projections.DilateGibbsTransfer

/-! # Product pairings, independent powers and integer linear forms -/

noncomputable section
open Finset Real
namespace Projections.Dilate.Gibbs
open Projections.Dilate.Dist ExactShin
open scoped Classical

variable {α G : Type} [AddCommGroup G]


namespace Pairing
variable {T : Type} [AddCommGroup T] (B : Pairing G T)


def power (ι : Type) [Fintype ι] : Pairing (ι → G) (ι → T) where
  χ t x := ∏ i, B.χ (t i) (x i)
  add := fun t x y => by simp [B.add,Finset.prod_mul_distrib]
  add' := fun t u x => by simp [B.add',Finset.prod_mul_distrib]
  norm := fun t x => by simp [norm_prod,B.norm]
  sep := by
    intro x hx
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    obtain ⟨t,ht⟩ := B.sep (x i) hi
    refine ⟨fun j => if i = j then t else 0,?_⟩
    have he (j : ι) : B.χ (if i = j then t else 0) (x j) =
        if i = j then B.χ t (x j) else 1 := by split <;> simp
    simpa only [he,prod_ite_eq,mem_univ,if_true] using ht

variable {ι : Type} [Fintype ι]

lemma lin_adjoint (a : ι → ℤ) :
    (B.power ι).Adjoint B (lin a) (fun x i => a i • x) := by
  intro t x
  change B.χ t (∑ i, a i • x i) = ∏ i, B.χ (a i • t) (x i)
  simp only [B.zsmul]
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,B.add,ih]

lemma trans_adjoint (a : ι → ℤ) :
    B.Adjoint (B.power ι) (fun x i => a i • x) (lin a) := by
  intro t x
  change ∏ i, B.χ (t i) (a i • x) = B.χ (∑ i, a i • t i) x
  simp only [← B.zsmul]
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,B.add',ih]

lemma spec_iid (P : Dist G) (t : ι → T) :
    (B.power ι).spec (iid ι P) t = ∏ i, B.spec P (t i) := by
  simp only [spec,phi,power]
  rw [iid_ceval_prod P (fun i => B.χ (t i)),map_prod]

lemma spec_point (t : T) : B.spec (point 0) t = 1 := by
  simp [spec,phi,ceval_point]

lemma spec_iid_pos (P : Dist G) (Q : Dist T) (h : ∀ t ∈ Q.raw.supp, 0 < B.spec P t) :
    ∀ t ∈ (iid ι Q).raw.supp, 0 < (B.power ι).spec (iid ι P) t := by
  intro t ht
  rw [B.spec_iid]
  exact prod_pos fun i _ => h _ (mem_iid.mp ht i)

lemma potential_iid (P : Dist G) (Q : Dist T) (h : ∀ t ∈ Q.raw.supp, 0 < B.spec P t) :
    (iid ι Q).ev (potential ((B.power ι).spec (iid ι P))) =
    (Fintype.card ι : ℝ)*Q.ev (potential (B.spec P)) := by
  rw [←iid_sum]
  apply ev_congr
  intro t ht
  simp only [potential,B.spec_iid,log_prod (fun i _ => (h _ (mem_iid.mp ht i)).ne'),
    sum_neg_distrib]

lemma potential_point (Q : Dist T) : Q.ev (potential (B.spec (point 0))) = 0 := by
  unfold potential
  simp [B.spec_point,ev_const]

end Pairing

end Projections.Dilate.Gibbs
