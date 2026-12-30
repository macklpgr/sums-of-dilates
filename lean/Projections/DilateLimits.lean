import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Projections.Dilate.Many

open Filter Real Topology
noncomputable section

/-- The least nonnegative integer u with k ≤ 2^u. -/
def bits (k : ℕ) : ℕ := Nat.clog 2 k

/-- Parameter for the near-linear bound. Only used for large k. -/
def tune (k : ℕ) : ℝ := log (bits k) - 2 * log (log (bits k))

def scaleRate (k : ℕ) : ℝ := (k : ℝ) * log k / log (log k)

theorem le_pow_bits (k : ℕ) : k ≤ 2 ^ bits k :=
  Nat.le_pow_clog (by decide) k

private theorem logTwo_pos : 0 < log 2 := log_pos (by norm_num)

private theorem log_top : Tendsto (fun k : ℕ => log k) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem log_log_top : Tendsto (fun k : ℕ => log (log k)) atTop atTop :=
  tendsto_log_atTop.comp log_top

theorem eventually_scaleRate_pos : ∀ᶠ k in atTop, 0 < scaleRate k := by
  filter_upwards [eventually_gt_atTop 0, log_top.eventually (eventually_gt_atTop 0),
    log_log_top.eventually (eventually_gt_atTop 0)] with k hk hl hll
  unfold scaleRate
  exact div_pos (mul_pos (Nat.cast_pos.mpr hk) hl) hll

theorem bits_eq_ceil {k : ℕ} (hk : 1 < k) :
    bits k = ⌈log k / log 2⌉₊ := by
  have hb : 0 < bits k := Nat.clog_pos (by decide) hk
  symm
  apply (Nat.ceil_eq_iff hb.ne').mpr
  constructor
  · apply (lt_div_iff₀ logTwo_pos).mpr
    rw [← log_pow]
    apply log_lt_log (by positivity)
    exact_mod_cast (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hk)
  · apply (div_le_iff₀ logTwo_pos).mpr
    rw [← log_pow]
    apply log_le_log (by exact_mod_cast (show 0 < k from Nat.zero_lt_of_lt hk))
    exact_mod_cast le_pow_bits k

theorem tendsto_bits_ratio :
    Tendsto (fun k : ℕ => (bits k : ℝ) / log k) atTop (𝓝 (1 / log 2)) := by
  have h := tendsto_nat_ceil_div_atTop.comp (log_top.atTop_div_const logTwo_pos)
  apply (h.div_const (log 2)).congr'
  filter_upwards [eventually_gt_atTop 1] with k hk
  simp only [Function.comp_apply, bits_eq_ceil hk]
  have hl := log_pos (show 1 < (k : ℝ) by exact_mod_cast hk)
  have h₂ := logTwo_pos
  field_simp

private theorem bits_top : Tendsto (fun k : ℕ => (bits k : ℝ)) atTop atTop := by
  have h := tendsto_bits_ratio.pos_mul_atTop (one_div_pos.mpr logTwo_pos) log_top
  apply h.congr'
  filter_upwards [log_top.eventually (eventually_gt_atTop 0)] with k hk
  exact div_mul_cancel₀ _ hk.ne'

private theorem log_bits_top : Tendsto (fun k : ℕ => log (bits k)) atTop atTop :=
  tendsto_log_atTop.comp bits_top

/-- Rounding to a whole number of bits changes its logarithm by a bounded term. -/
theorem tendsto_log_bits_ratio :
    Tendsto (fun k : ℕ => log (bits k) / log (log k)) atTop (𝓝 1) := by
  have h := tendsto_bits_ratio.log (one_div_pos.mpr logTwo_pos).ne'
  have ht := (h.div_atTop log_log_top).add_const 1
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [bits_top.eventually (eventually_gt_atTop 0),
    log_top.eventually (eventually_gt_atTop 0),
    log_log_top.eventually (eventually_gt_atTop 0)] with k hu hl hll
  rw [log_div hu.ne' hl.ne']
  field_simp
  ring

theorem tendsto_tune_ratio :
    Tendsto (fun k : ℕ => tune k / log (log k)) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ => log (log (bits k)) / log (bits k)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_bits_top
  have ht := tendsto_log_bits_ratio.sub ((h.const_mul 2).mul tendsto_log_bits_ratio)
  rw [mul_zero, zero_mul, sub_zero] at ht
  apply ht.congr'
  filter_upwards [log_bits_top.eventually (eventually_gt_atTop 0),
    log_log_top.eventually (eventually_gt_atTop 0)] with k hu hll
  unfold tune
  field_simp

theorem eventually_tune_pos : ∀ᶠ k in atTop, 0 < tune k := by
  filter_upwards [tendsto_tune_ratio.eventually_const_lt zero_lt_one,
    log_log_top.eventually (eventually_gt_atTop 0)] with k h hll
  exact (div_pos_iff_of_pos_right hll).mp h

theorem exp_tune {k : ℕ} (hk : 1 < (bits k : ℝ)) :
    exp (tune k) = (bits k : ℝ) / log (bits k) ^ 2 := by
  rw [tune, exp_sub, exp_log (zero_lt_one.trans hk), two_mul, exp_add,
    exp_log (log_pos hk), sq]

private theorem tendsto_bits_div_nat :
    Tendsto (fun k : ℕ => (bits k : ℝ) / k) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => log k / k) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have ht := tendsto_bits_ratio.mul h
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [log_top.eventually (eventually_gt_atTop 0)] with k hl
  rw [← mul_div_assoc, div_mul_cancel₀ _ hl.ne']

/-- The linear and exponential terms both disappear on division by k log k / log log k.
The coefficient b of ku/x alone determines the limit, for every fixed D. -/
theorem tendsto_budget_ratio (a b c d D : ℝ) :
    Tendsto (fun k : ℕ => (a * k + b * k * bits k / tune k +
      (c * bits k + d * (D * k + 1)) * exp (tune k)) / scaleRate k)
      atTop (𝓝 (b / log 2)) := by
  have hl : Tendsto (fun k : ℕ => log (log k) / log k) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_top
  have hi : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₁ := hl.const_mul a
  have h₂ := (tendsto_bits_ratio.const_mul b).div tendsto_tune_ratio one_ne_zero
  have h₃ := (tendsto_bits_div_nat.const_mul c).add ((hi.const_add D).const_mul d)
  have h₄ := ((h₃.mul tendsto_bits_ratio).div tendsto_log_bits_ratio one_ne_zero).div_atTop
    log_bits_top
  have ht := (h₁.add h₂).add h₄
  rw [mul_zero, zero_add, div_one, add_zero, ← mul_div_assoc, mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0, bits_top.eventually (eventually_gt_atTop 1),
    log_top.eventually (eventually_gt_atTop 0), log_log_top.eventually (eventually_gt_atTop 0),
    eventually_tune_pos] with k hk hu hlog hll hx
  have hj := log_pos hu
  simp only [Pi.div_apply]
  rw [exp_tune hu, scaleRate, add_div, add_div]
  congr 1
  · congr 1
    · field_simp
    · field_simp
  · field_simp

theorem tendsto_sharp_ratio (D : ℝ) :
    Tendsto (fun k : ℕ => (37 * (k : ℝ) + (k : ℝ) * bits k / tune k +
      (3 * (bits k : ℝ) + 18 * (D * k + 1)) * exp (tune k)) / scaleRate k)
      atTop (𝓝 (1 / log 2)) := by
  simpa only [one_mul] using tendsto_budget_ratio 37 1 3 18 D

private theorem tendsto_log_three_ratio :
    Tendsto (fun k : ℕ => log (log (3 * (k : ℝ))) / log (log k)) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ => log (3 * (k : ℝ)) / log k) atTop (𝓝 1) := by
    have ht := ((tendsto_const_nhds (x := log 3)).div_atTop log_top).add_const 1
    rw [zero_add] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0, log_top.eventually (eventually_gt_atTop 0)]
      with k hk hl
    rw [log_mul (by norm_num) (by positivity), add_div, div_self hl.ne']
  have ht := ((h.log one_ne_zero).div_atTop log_log_top).add_const 1
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0, log_top.eventually (eventually_gt_atTop 0),
    log_log_top.eventually (eventually_gt_atTop 0)] with k hk hl hll
  have hp : 0 < log (3 * (k : ℝ)) := by
    rw [log_mul (by norm_num) (by positivity)]
    exact add_pos (log_pos (by norm_num)) hl
  rw [log_div hp.ne' hl.ne', sub_div, div_self hll.ne', sub_add_cancel]

theorem log_log_three_pos {k : ℕ} (hk : 3 ≤ k) : 0 < log (log (3 * (k : ℝ))) := by
  have hk' : 3 ≤ (k : ℝ) := by exact_mod_cast hk
  apply log_pos
  rw [log_mul (by norm_num) (by positivity)]
  have ht := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3)
  exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < (1 - 3⁻¹) + (1 - 3⁻¹))
    (add_le_add ht (ht.trans (log_le_log (by norm_num) hk')))

/-- A single constant covers every k ≥ 3. We choose x = 1 on a finite initial segment. -/
theorem exists_rate_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 3 ≤ k → ∃ x : ℝ, 0 < x ∧
      37 * (k : ℝ) + (k : ℝ) * bits k / x +
        (3 * (bits k : ℝ) + 18 * ((k : ℝ) + 1)) * exp x ≤
      C * ((k : ℝ) * log k / log (log (3 * (k : ℝ)))) := by
  let E (k : ℕ) (x : ℝ) := 37 * (k : ℝ) + (k : ℝ) * bits k / x +
    (3 * (bits k : ℝ) + 18 * ((k : ℝ) + 1)) * exp x
  let R (k : ℕ) := (k : ℝ) * log k / log (log (3 * (k : ℝ)))
  have h : Tendsto (fun k => E k (tune k) / R k) atTop (𝓝 (1 / log 2)) := by
    have ht := (tendsto_sharp_ratio 1).mul tendsto_log_three_ratio
    rw [mul_one] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 3, log_top.eventually (eventually_gt_atTop 0),
      log_log_top.eventually (eventually_gt_atTop 0)] with k hk hl hll
    have hp := log_log_three_pos hk
    have hk' : 0 < k := lt_of_lt_of_le (by decide) hk
    simp only [one_mul, R, E, scaleRate]
    field_simp
  let B := 1 / log 2 + 1
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_tune_pos.and
    (h.eventually_lt_const (show 1 / log 2 < B from lt_add_one _)))
  obtain ⟨M,hM⟩ := ((Set.finite_Iio N).image (fun k => E k 1 / R k)).bddAbove
  have hB : 0 < B := add_pos (one_div_pos.mpr logTwo_pos) zero_lt_one
  refine ⟨max B M, hB.trans_le (le_max_left _ _), ?_⟩
  intro k hk
  have hR : 0 < R k := by
    have hk' : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k from lt_of_lt_of_le (by decide) hk)
    exact div_pos (mul_pos (zero_lt_one.trans hk') (log_pos hk')) (log_log_three_pos hk)
  rcases le_or_gt N k with hnk|hkn
  · obtain ⟨hx,he⟩ := hN k hnk
    exact ⟨tune k, hx, (div_le_iff₀ hR).mp (he.le.trans (le_max_left _ _))⟩
  · have he : E k 1 / R k ≤ M := hM ⟨k,hkn,rfl⟩
    exact ⟨1, zero_lt_one, (div_le_iff₀ hR).mp (he.trans (le_max_right _ _))⟩

end
end Projections.Dilate.Many
