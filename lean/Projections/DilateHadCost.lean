import Projections.DilateHadTail

/-! # Pricing the first noise and one block of signed digits -/
noncomputable section
namespace Projections.Dilate.Had
open Projections.Dilate.Dist ExactShin
open scoped Classical
variable {G : Type} [AddCommGroup G]

variable {P Q : Dist G} {C : ℝ} {k l : ℕ}

def price (P Q : Dist G) (k : ℕ) : ℝ :=
  2*((Z P Q (2^(4*k)+2^(3*k))).H - (Z P Q (2^(3*k))).H) +
    2*(2:ℝ)^k*bump P Q (2^(2*k))

lemma price_bound (h : IndControl P Q C (2^(6*k))) (hk : 10 ≤ k)
    (hc : (2:ℝ)^k ≤ C) :
    (2:ℝ)^k * (price P Q k - 2*k*d P Q) ≤ 40*k*k*d P Q := by
  have h₁ := more_bound h hk hc
  have h₂ := packet_gap h hk hc (j:=k) le_rfl
  rw [show 3*k+k = 4*k by omega] at h₂
  unfold g at h₂
  have h₃ := bump_bound h hk hc (i:=2*k) (by omega) (by omega)
  rw [show 2*k = k+k by omega, pow_add (2:ℝ),← show 2*k = k+k by omega] at h₃
  have ho : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h₄ : 1*d P Q ≤ (k:ℝ)*k*d P Q :=
    mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le ho ho) (d_nonneg P Q)
  unfold price
  linarith only [h₁,h₂,h₃,h₄,d_nonneg P Q]

lemma sum_bound (h : IndControl P Q C (2^(6*k))) (hk : 10 ≤ k)
    (hc : (2:ℝ)^k ≤ C) (hl : l*k ≤ 2^k + k) :
    (l:ℝ) * (price P Q k - 2*k*d P Q) ≤ 80*k*d P Q := by
  have h₁ := mul_le_mul_of_nonneg_left (price_bound h hk hc) (Nat.cast_nonneg (α:=ℝ) l)
  have h₂ : (l:ℝ)*k ≤ 2*2^k := by
    exact_mod_cast (show l*k ≤ 2*2^k by have := size hk; omega)
  have hd := d_nonneg P Q
  have h₃ := mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ (k:ℝ)*d P Q by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^k by positivity)
  linarith only [h₁,h₃]

lemma initial (h : IndControl P Q C (2^(6*k))) (hk : 10 ≤ k)
    (hc : (2:ℝ)^k ≤ C) :
    (Z P Q (2^(3*k))).H - M P Q ≤ 9*k*d P Q := by
  have h₁ := (control_both h hk hc (i:=3*k) (by omega)).1
  have h₂ : 24 + 2*((↑(3*k)):ℝ) ≤ 9*k := by
    have hk' : 10 ≤ (k:ℝ) := by exact_mod_cast hk
    push_cast
    linarith only [hk']
  exact h₁.trans (mul_le_mul_of_nonneg_right h₂ (d_nonneg P Q))

lemma cost (P Q : Dist G) (k l : ℕ) {a b : ℤ}
    (ha : a.natAbs < 2^(k*l)) (hb : b.natAbs < 2^(k*l)) :
    ((P.sc a).cv (Q.sc b)).H ≤ (Z P Q (2^(3*k))).H + l * price P Q k := by
  rw [pow_mul] at ha hb
  have hh := blocks_nat P Q (2^(2*k)) k l ha hb
  dsimp only at hh
  rw [← pow_add,show 2*k+k = 3*k by omega,Nat.mul_add,Nat.mul_one,← pow_add,
    show 3*k+k = 4*k by omega,Nat.cast_pow,Nat.cast_ofNat] at hh
  exact hh

end Projections.Dilate.Had
