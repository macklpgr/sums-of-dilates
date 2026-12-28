import Projections.DilateDigits

namespace Projections.Dilate

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

def bin (x : ℝ) : ℝ := log x / log 2

theorem bin_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : bin x ≤ bin y :=
  div_le_div_of_nonneg_right (log_le_log hx h) (log_nonneg (by norm_num))

theorem bin_pow (n : ℕ) : bin (2^n) = (n:ℝ) := by
  rw [bin,log_pow,mul_div_cancel_right₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne']

theorem bin_double {x : ℝ} (hx : 0 < x) : bin (2*x) = bin x + 1 := by
  rw [bin,bin,log_mul (by norm_num) hx.ne',add_div,div_self (log_pos (by norm_num : (1:ℝ)<2)).ne',
    add_comm]

theorem bin_le {x y : ℝ} (hy : 0 < y) (h : bin x < bin y) : x < y :=
  lt_of_not_ge fun h' => h.not_ge (bin_mono hy h')

theorem of_bin_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : bin x ≤ bin y) : x ≤ y := by
  have h' : log x ≤ log y := (div_le_div_iff_of_pos_right
    (log_pos (by norm_num : (1:ℝ)<2))).mp h
  exact (log_le_log_iff hx hy).mp h'

theorem bin_lb {H t : ℕ} (h : 2^t ≤ H) : (t:ℝ) ≤ bin H :=
  (bin_pow t).ge.trans (bin_mono (by positivity) (by exact_mod_cast h))

theorem bits {H : ℕ} (h : 1 ≤ H) :
    ∃ n : ℕ, H < 2^n ∧ 2^n ≤ 2*H ∧ bin H < n ∧ (n:ℝ) ≤ bin H + 1 := by
  have he : 0 < (H:ℝ) := by exact_mod_cast h
  have hh : 0 ≤ bin H := by simpa only [Nat.cast_zero] using bin_lb (show 2^0 ≤ H by simpa using h)
  let n := ⌊bin H⌋₊ + 1
  have hl : bin H < n := by simpa only [n,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (bin H)
  have hu : (n:ℝ) ≤ bin H + 1 := by
    simpa only [n,Nat.cast_add,Nat.cast_one] using add_le_add_left (Nat.floor_le hh) 1
  refine ⟨n,?_,?_,hl,hu⟩
  · have t : (H:ℝ) < 2^n := bin_le (by positivity) (by rwa [bin_pow])
    exact_mod_cast t
  · have t : (2:ℝ)^n ≤ 2*H := of_bin_le (by positivity) (by positivity)
      (by rwa [bin_pow,bin_double he])
    exact_mod_cast t

theorem root_bits {n : ℕ} (hn : 16 ≤ n) :
    ∃ k : ℕ, 4 ≤ k ∧ n ≤ k*k ∧ k*k ≤ n + 2*k ∧ (k:ℝ) ≤ √n + 1 := by
  let k := ⌊√(n:ℝ)⌋₊ + 1
  have h₁ : √(n:ℝ) < k := by
    simpa only [k,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (√(n:ℝ))
  have h₂ : (k:ℝ) ≤ √n + 1 := by
    simpa only [k,Nat.cast_add,Nat.cast_one] using
      add_le_add_left (Nat.floor_le (sqrt_nonneg (n:ℝ))) 1
  have hs := sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have hp := sqrt_nonneg (n:ℝ)
  have hl : (4:ℝ) ≤ k := by
    have e : (16:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  refine ⟨k,by exact_mod_cast hl,?_,?_,h₂⟩
  · have e : (n:ℝ) ≤ k*k := by nlinarith
    exact_mod_cast e
  · have e : (k:ℝ)*k ≤ n + 2*k := by nlinarith
    exact_mod_cast e

end
end Projections.Dilate

