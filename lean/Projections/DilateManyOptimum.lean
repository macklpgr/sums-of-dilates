import Projections.DilateManyGrowth

namespace Projections.Dilate.Many

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist


variable {k r j : ℕ} {Q : Dist G} {l : Terms G} {ε : ℝ}

theorem Near.implicit_bound (h : Near k r ε Q l) (hc : 40 ≤ opt k r)
    (he : 0 ≤ ε) (hj : k ≤ 2^j) (ht : 4*(2:ℝ)^j*ε ≤ 1) (hk : 0 < k) :
    k * (opt k r-ε-3) < 33 + (6*j+42*r) * exp (j*factor (opt k r)) := by
  have hu := input_upper Q h.size (h.len.le.trans hj) (by positivity)
  have hh := mul_lt_mul_of_pos_left (h.good.trans_le hu) (show 0 < (k:ℝ) by exact_mod_cast hk)
  have hg := h.size_bound hc he j ht
  have hi := mul_le_mul_of_nonneg_left (h.rate hc he j ht) (show 0 ≤ (r:ℝ) by positivity)
  unfold level at hg
  unfold inc at hi
  apply lt_of_mul_lt_mul_right _ h.pos.le
  linarith only [hg,hi,hh]

theorem opt_implicit (hk : 0 < k) (hj : k ≤ 2^j) (hc : 40 ≤ opt k r) :
    k * (opt k r - 4) < 33 + (6*j + 42*r) * exp (j*factor (opt k r)) := by
  let ε := 1 / (4*(2:ℝ)^j)
  have he : 0 < ε := by unfold ε; positivity
  have hb : ε ≤ 1 := by
    dsimp [ε]
    rw [div_le_iff₀ (by positivity : 0 < 4*(2:ℝ)^j)]
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j)]
  obtain ⟨F,i,Q,l,h⟩ := find he (hb.trans (show 1 ≤ opt k r by linarith))
  have hh : 4*(2:ℝ)^j*ε ≤ 1 := by dsimp [ε]; field_simp; exact le_rfl
  apply lt_of_le_of_lt _ (h.implicit_bound hc he.le hj hh hk)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- A two-parameter upper bound. Taking j about log₂ k and x just below
log j gives the near-linear estimate for r comparable to k. -/
theorem opt_bound (hk : 0 < k) (hj : k ≤ 2^j) (r : ℕ) {x : ℝ} (hx : 0 < x) :
    k * opt k r ≤ 40*k + 3*k*j/x + (6*j+42*r)*exp x := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  rcases le_total (opt k r) (40+3*j/x) with h|h
  · have hh := mul_le_mul_of_nonneg_left h hp.le
    rw [mul_add,mul_div_assoc',← mul_assoc,mul_comm (k:ℝ) 3] at hh
    linarith only [hh,show 0 ≤ (6*(j:ℝ)+42*r)*exp x by positivity]
  have hc : 40 ≤ opt k r := by linarith [show 0 ≤ 3*(j:ℝ)/x by positivity]
  have ha : (j:ℝ)*factor (opt k r) ≤ x := by
    rw [factor,← mul_div_assoc,div_le_iff₀ (by linarith : 0 < opt k r-2)]
    have he : 3*(j:ℝ)/x ≤ opt k r-40 := by linarith
    linarith only [(div_le_iff₀ hx).mp he,hx]
  have he := mul_le_mul_of_nonneg_left (exp_le_exp.mpr ha) (show 0 ≤ 6*(j:ℝ)+42*r by positivity)
  linarith only [opt_implicit hk hj hc,he,show (1:ℝ) ≤ k by exact_mod_cast hk,
    show 0 ≤ 3*(k:ℝ)*j/x by positivity]

end
end Projections.Dilate.Many

