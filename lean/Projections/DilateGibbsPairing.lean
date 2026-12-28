import Projections.DilateGibbsSelect
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.Real

/-! # Finite duality with explicit character pairings -/

noncomputable section
open Finset Real
namespace Projections.Dilate.Gibbs
open Projections.Dilate.Dist ExactShin
open scoped Classical

variable {α G : Type} [AddCommGroup G]


structure Pairing (G T : Type) [AddCommGroup G] [AddCommGroup T] where
  χ : T → G → ℂ
  add : ∀ t x y, χ t (x+y) = χ t x * χ t y
  add' : ∀ t u x, χ (t+u) x = χ t x * χ u x
  norm : ∀ t x, ‖χ t x‖ = 1
  sep : ∀ x, x ≠ 0 → ∃ t, χ t x ≠ 1

namespace Pairing

variable {T : Type} [AddCommGroup T] (B : Pairing G T)

lemma ne (t : T) (x : G) : B.χ t x ≠ 0 := by
  intro he
  simpa [he] using B.norm t x

@[simp] lemma zero (t : T) : B.χ t 0 = 1 := by
  apply mul_left_cancel₀ (B.ne t 0)
  rw [← B.add,zero_add,mul_one]

@[simp] lemma zero' (x : G) : B.χ 0 x = 1 := by
  apply mul_left_cancel₀ (B.ne 0 x)
  rw [← B.add',zero_add,mul_one]

lemma neg (t : T) (x : G) : B.χ t (-x) = starRingEnd ℂ (B.χ t x) := by
  apply mul_left_cancel₀ (B.ne t x)
  rw [← B.add,add_neg_cancel,B.zero,Complex.mul_conj,Complex.normSq_eq_norm_sq,B.norm]
  simp

lemma neg' (t : T) (x : G) : B.χ (-t) x = starRingEnd ℂ (B.χ t x) := by
  apply mul_left_cancel₀ (B.ne t x)
  rw [← B.add',add_neg_cancel,B.zero',Complex.mul_conj,Complex.normSq_eq_norm_sq,B.norm]
  simp

lemma sub (t : T) (x y : G) : B.χ t (x-y) = B.χ t x * starRingEnd ℂ (B.χ t y) := by
  rw [sub_eq_add_neg,B.add,B.neg]

lemma zsmul (t : T) (m : ℤ) (x : G) : B.χ (m • t) x = B.χ t (m • x) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih => rw [add_smul,add_smul,one_smul,one_smul,B.add',B.add,ih]
  | pred n ih => rw [sub_smul,sub_smul,one_smul,one_smul,sub_eq_add_neg,
      B.add',B.neg',B.sub,ih]

lemma ortho [Fintype T] [DecidableEq G] (x : G) :
    ∑ t, B.χ t x = if x = 0 then (Fintype.card T : ℂ) else (0 : ℂ) := by
  split
  · subst x; simp
  · rename_i hn
    obtain ⟨u,hu⟩ := B.sep x hn
    have he : ∑ t, B.χ t x = B.χ u x * ∑ t, B.χ t x := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.addLeft u).symm _ _ fun t => by
        rw [← B.add']
        simp
    exact (mul_eq_zero.mp (show (B.χ u x - 1) * (∑ t, B.χ t x) = 0 by
      rw [sub_mul,one_mul,←he,sub_self])).resolve_left (sub_ne_zero.mpr hu)

def square : Pairing (G × G) (T × T) where
  χ t x := B.χ t.1 x.1 * B.χ t.2 x.2
  add := fun t x y => by simp only [Prod.fst_add,Prod.snd_add,B.add]; ring
  add' := fun t u x => by simp only [Prod.fst_add,Prod.snd_add,B.add']; ring
  norm := fun t x => by rw [norm_mul,B.norm,B.norm,one_mul]
  sep := by
    intro x hx
    by_cases h : x.1 = 0
    · have hn : x.2 ≠ 0 := fun e => hx (Prod.ext h e)
      obtain ⟨t,ht⟩ := B.sep _ hn
      exact ⟨(0,t),by simpa using ht⟩
    · obtain ⟨t,ht⟩ := B.sep _ h
      exact ⟨(t,0),by simpa using ht⟩

def cyclic (n : ℕ) [NeZero n] : Pairing (ZMod n) (ZMod n) where
  χ t x := ((ZMod.toAddCircle (t*x)).toCircle : ℂ)
  add := by intros; simp [mul_add,AddCircle.toCircle_add]
  add' := by intros; simp [add_mul,AddCircle.toCircle_add]
  norm := fun _ _ => Circle.norm_coe _
  sep := by
    intro x hx
    refine ⟨1,?_⟩
    rw [one_mul]
    intro he
    apply hx
    apply (ZMod.toAddCircle_injective n)
    apply AddCircle.injective_toCircle one_ne_zero
    rw [map_zero,AddCircle.toCircle_zero]
    exact Circle.coe_eq_one.mp he

end Pairing

end Projections.Dilate.Gibbs
