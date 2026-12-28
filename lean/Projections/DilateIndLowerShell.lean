import Projections.DilateSets

/-! # A finite Gibbs bound at the scale of the second moment

Pair positive and negative shells of integer width B.  Their comparison masses
decrease geometrically, so no approximation by continuous distributions is needed.
-/
noncomputable section
namespace Projections.Dilate.IndLower
open ExactShin Real Finset Projections.Dilate.Dist
open scoped Classical

def shell (B : ℕ) (x : ℤ) := x.natAbs / B

lemma cardinal (A : Finset ℤ) {B : ℕ} (hB : 0 < B) (j : ℕ) :
    #{x ∈ A | shell B x = j} ≤ 2*B := by
  let a : ℤ := ↑(j*B)
  let S := Ico a (a+B) ∪ Ioc (-(a+B)) (-a)
  have hs : {x ∈ A | shell B x = j} ⊆ S := by
    intro x hx
    have h : x.natAbs / B = j := (mem_filter.mp hx).2
    have hlo := Nat.div_mul_le_self x.natAbs B
    have hhi := Nat.lt_mul_div_succ x.natAbs hB
    rw [h] at hlo
    rw [h,mul_add,mul_one,mul_comm B j] at hhi
    simp only [S,a,mem_union,mem_Ico,mem_Ioc]
    omega
  apply (card_le_card hs).trans
  apply (card_union_le _ _).trans
  rw [Int.card_Ico,Int.card_Ioc]
  omega

lemma geom (m : ℕ) : ∑ i ∈ range m, ((2:ℝ)⁻¹)^i ≤ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ']
    simp only [pow_succ,← sum_mul,pow_zero]
    linarith

def weight (B : ℕ) (x : ℤ) := ((2:ℝ)⁻¹)^(shell B x) / (4*B)

lemma mass (A : Finset ℤ) {B : ℕ} (hB : 0 < B) : ∑ x ∈ A, weight B x ≤ 1 := by
  let m := A.sup (shell B) + 1
  have hm (x) (hx : x ∈ A) : shell B x ∈ range m :=
    mem_range.mpr (Nat.lt_succ_of_le (le_sup hx))
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ j ∈ range m, ((2:ℝ)⁻¹)^j / 2 := by
      apply sum_le_sum
      intro j _
      have he : (∑ x ∈ A with shell B x = j, weight B x) =
          ∑ _x ∈ A with shell B _x = j, ((2:ℝ)⁻¹)^j / (4*B) := by
        apply sum_congr rfl
        intro x hx
        rw [weight,(mem_filter.mp hx).2]
      rw [he,sum_const,nsmul_eq_mul]
      have hb : (#{x ∈ A | shell B x = j}:ℝ) ≤ 2*B := by
        exact_mod_cast cardinal A hB j
      apply (mul_le_mul_of_nonneg_right hb (by positivity)).trans
      have hp : (0:ℝ) < B := by exact_mod_cast hB
      apply le_of_eq
      field_simp
      ring
    _ ≤ 1 := by
      simp only [div_eq_mul_inv, ← sum_mul]
      linarith only [geom m]

end Projections.Dilate.IndLower
