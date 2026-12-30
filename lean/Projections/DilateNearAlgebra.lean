import Projections.DilateAnchorSharp

namespace Projections.Dilate.Anchor

open Real

/-- The rounding in the bit count costs at most a factor two. -/
private theorem bit_ceiling {k : ℕ} (hk : 0 < k) : (2:ℝ)^(Nat.clog 2 k) ≤ 2*k := by
  suffices 2^(Nat.clog 2 k) ≤ 2*k by exact_mod_cast this
  cases hu : Nat.clog 2 k with
  | zero => rw [pow_zero]; omega
  | succ v =>
    have hv : 2^v < k := Nat.pow_lt_of_lt_clog (by omega)
    rw [pow_succ']
    omega

/-- Absorb the excess over the desired coefficient of u in the linear term.
Bernoulli's inequality lets us pay for u and the geometric factor together. -/
private theorem bit_remainder {k u : ℕ} {θ : ℝ}
    (hk : 0 < k) (hu : u = Nat.clog 2 k) (hθ : 0 ≤ θ) (ht : θ ≤ 1/24) :
    ((u:ℝ)/4 + 39/4) * (1+θ)^u ≤ 20*k := by
  have hb := one_add_mul_le_pow (a:=(1:ℝ)/24) (by norm_num) u
  calc
    _ ≤ (10*(1+(u:ℝ)*(1/24))) * (1+1/24)^u := by
      gcongr
      linarith only [Nat.cast_nonneg u (α:=ℝ)]
    _ ≤ 10*(1+(1:ℝ)/24)^u * (1+1/24)^u := by gcongr
    _ = 10*((1+(1:ℝ)/24)^2)^u := by rw [mul_assoc, ← sq, ← pow_mul, mul_comm u, pow_mul]
    _ ≤ 10*(2:ℝ)^u := by gcongr; norm_num
    _ ≤ 20*k := by rw [hu]; linarith only [bit_ceiling hk]

/-- Take one bit per block. Below the threshold the estimate is immediate.
Above it the geometric factor up to the bit count is at most exp x. -/
theorem near_algebra {k r u : ℕ} {L x : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hu : u = Nat.clog 2 k) (hx : 0 < x)
    (h : 0 < L → L ≤ 6 + ((u:ℝ)+3+4*r)*((1+41*((k:ℝ)/L))*(1+(k:ℝ)/L)^(u+4))) :
    L + 12*k ≤ 36*k + k*u/x + (3*u+18*r)*exp x := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 ≤ (k:ℝ)*u/x := by positivity
  by_cases hL : L ≤ 24*k + k*u/x
  · linarith only [hL, show 0 ≤ (3*(u:ℝ)+18*r)*exp x by positivity]
  have hpos : 0 < L := by linarith only [hL, hk', hp]
  let θ := (k:ℝ)/L
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have ht : θ ≤ 1/24 := by
    unfold θ
    rw [div_le_iff₀ hpos]
    linarith only [hL, hp]
  have hux : u*θ ≤ x := by
    have hs : (k:ℝ)*u/x ≤ L := by linarith only [hL, hk']
    rw [← mul_div_assoc, div_le_iff₀ hpos]
    linarith only [(div_le_iff₀ hx).mp hs]
  have he : (1+θ)^u ≤ exp x := by
    refine le_trans ?_ (exp_le_exp.mpr hux)
    rw [exp_nat_mul]
    gcongr
    linarith only [add_one_le_exp θ]
  have hc : (1+41*θ)*(1+θ)^4 ≤ 13/4 := by
    calc
      _ ≤ (1+41*((1:ℝ)/24))*(1+1/24)^4 := by gcongr
      _ ≤ 13/4 := by norm_num
  have ha := h hpos
  rw [pow_add, mul_comm ((1+(k:ℝ)/L)^u), ← mul_assoc] at ha
  have hb := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc (show 0 ≤ (1+θ)^u by positivity))
    (show 0 ≤ (u:ℝ)+3+4*r by positivity)
  have hd := mul_le_mul_of_nonneg_left he (show 0 ≤ 3*(u:ℝ)+13*r by positivity)
  have hf : 1 ≤ (r:ℝ)*exp x := one_le_mul_of_one_le_of_one_le hr' (one_le_exp_iff.mpr hx.le)
  linarith only [ha, hb, hd, hf, hk', hp, bit_remainder hk hu hθ ht]

end Projections.Dilate.Anchor
