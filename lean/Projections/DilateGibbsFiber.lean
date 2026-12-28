import Projections.DilateGibbsList

/-! # A large fiber bounds the entire linear image -/

noncomputable section
open Finset Real
namespace Projections.Dilate.Gibbs
open Projections.Dilate.Dist ExactShin
open scoped Classical

variable {α G : Type} [AddCommGroup G]

variable {H : Type} [AddCommGroup H]

def Flat (P : Dist α) : Prop := ∀ x ∈ P.raw.supp, P.raw.w x ≤ exp (-P.H)

lemma flat_uniform (A : Finset α) (hA : A.Nonempty) : Flat (Dist.uniform A hA) := by
  intro x hx
  have hp : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
  rw [H_uniform,exp_neg,exp_log hp]
  change (if x ∈ A then (A.card : ℝ)⁻¹ else 0) ≤ _
  rw [if_pos (show x ∈ A from hx)]

omit [AddCommGroup G] in
lemma Flat.prod {P : Dist α} {Q : Dist G} (hp : Flat P) (hq : Flat Q) : Flat (P.prod Q) := by
  intro z hz
  rw [H_prod,neg_add,exp_add]
  exact mul_le_mul (hp _ (mem_prod.mp hz).1) (hq _ (mem_prod.mp hz).2)
    (Q.raw.nonneg _) (exp_pos _).le

lemma Flat.iid {P : Dist α} (hp : Flat P) (ι : Type) [Fintype ι] : Flat (iid ι P) := by
  intro x hx
  rw [iid_H,←mul_neg,exp_nat_mul]
  have he := prod_le_prod (s := univ) (fun i _ => P.raw.nonneg (x i))
    (fun i _ => hp _ (mem_iid.mp hx i))
  rw [prod_const,card_univ] at he
  exact he

lemma max_atom (P : Dist α) : ∃ z ∈ P.raw.supp, collision P ≤ P.raw.w z := by
  have hn : P.raw.supp.Nonempty := by simpa using P.raw.image_nonempty id
  obtain ⟨z,hz,hm⟩ := exists_max_image P.raw.supp P.raw.w hn
  refine ⟨z,hz,?_⟩
  calc
    _ ≤ ∑ x ∈ P.raw.supp, P.raw.w x * P.raw.w z := sum_le_sum fun x hx => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hm _ hx) (P.raw.nonneg x)
    _ = _ := by rw [←sum_mul,P.raw.total,one_mul]

lemma image_fiber (P : Dist G) (F : G → H) (hF : ∀ x y, F (x+y) = F x + F y)
    (B : Finset G) (hB : ∀ x ∈ P.raw.supp, ∀ y ∈ P.raw.supp, x+y ∈ B) (z : H) :
    (P.map F).raw.supp.card * (P.raw.supp.filter fun x => F x = z).card ≤ B.card := by
  have hs (t : H) (ht : t ∈ (P.map F).raw.supp) : ∃ x ∈ P.raw.supp, F x = t :=
    mem_map.mp ht
  choose! r hr he using hs
  rw [←card_product]
  apply card_le_card_of_injOn (fun p => r p.1 + p.2)
  · intro p hp
    obtain ⟨ht,hx⟩ := mem_product.mp hp
    exact hB _ (hr _ ht) _ (mem_filter.mp hx).1
  · rintro ⟨t,x⟩ hp ⟨u,y⟩ hq h
    obtain ⟨ht,hx⟩ := mem_product.mp hp
    obtain ⟨hu,hy⟩ := mem_product.mp hq
    change r t + x = r u + y at h
    have hf := congrArg F h
    rw [hF,hF,he _ ht,he _ hu,(mem_filter.mp hx).2,(mem_filter.mp hy).2] at hf
    have : t = u := add_right_cancel hf
    subst u
    exact Prod.ext rfl (add_left_cancel h)

theorem card_image (P : Dist G) (hp : Flat P) (F : G → H) (hF : ∀ x y, F (x+y) = F x + F y)
    (B : Finset G) (hB : ∀ x ∈ P.raw.supp, ∀ y ∈ P.raw.supp, x+y ∈ B) :
    log (P.map F).raw.supp.card ≤ -log (collision (P.map F)) + log B.card - P.H := by
  obtain ⟨z,hz,hc⟩ := max_atom (P.map F)
  let L := P.raw.supp.filter fun x => F x = z
  have hm : (P.map F).raw.w z ≤ (L.card : ℝ) * exp (-P.H) := by
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro x hx
    exact hp _ (mem_filter.mp hx).1
  have hk : ((P.map F).raw.supp.card : ℝ)*L.card ≤ (B.card : ℝ) := by
    exact_mod_cast image_fiber P F hF B hB z
  have h₁ : (0 : ℝ) < (P.map F).raw.supp.card :=
    by exact_mod_cast Finset.card_pos.mpr (show (P.map F).raw.supp.Nonempty from ⟨z,hz⟩)
  have h₂ := collision_pos (P.map F)
  have h₃ : (0 : ℝ) < B.card := by
    obtain ⟨x,hx,_⟩ := mem_map.mp hz
    exact_mod_cast Finset.card_pos.mpr (show B.Nonempty from ⟨_,hB x hx x hx⟩)
  have hl : ((P.map F).raw.supp.card : ℝ) * collision (P.map F) ≤
      (B.card : ℝ) * exp (-P.H) := by
    apply le_trans (mul_le_mul_of_nonneg_left (hc.trans hm) h₁.le)
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right hk (exp_pos _).le
  have he := log_le_log (mul_pos h₁ h₂) hl
  rw [log_mul h₁.ne' h₂.ne',log_mul h₃.ne' (exp_pos _).ne',log_exp] at he
  linarith only [he]

end Projections.Dilate.Gibbs
