import Projections.DilateConstants
import Projections.DilateLimits

namespace Projections.Dilate.Many

open Real Filter Topology Projections.Dilate.Dist Projections.Dilate.Gibbs
open scoped Classical
noncomputable section
variable {G : Type} [AddCommGroup G] {A : Finset G} {k r : ℕ}

private theorem transfer (w : List ℤ) (hA : A.Nonempty) (hw : fits r w)
    {E : ℝ} (he : 0 ≤ E) (hc : Anchor.C true w.length r + 12*w.length ≤ E) :
    log (sumset w A).card ≤ log A.card + (w.length + E) * spread A := by
  let P := Dist.uniform A hA
  have hd : D true P P ≤ spread A := by
    unfold spread
    linarith only [D_uniform hA hA]
  have ht := Anchor.anchor_gain true P hw
  have hn : (roll P (point 0) w).H ≤ (roll P P w).H := by
    simpa only [← roll_left,cv_zero] using H_cv_right P (roll P (point 0) w)
  rw [show P.H = _ from H_uniform A hA] at ht
  have hb := log_size w hA
  change log (sumset w A).card ≤ (roll P (point 0) w).H + _ at hb
  linarith only [hb,hn,ht,mul_le_mul_of_nonneg_right hc (D_nonneg true P P),
    mul_le_mul_of_nonneg_left hd he]

/-- The first set estimate in the last paragraph of the proof on page 9 of v1. -/
theorem cardinality_radix (w : List ℤ) (hA : A.Nonempty) (hk : 0 < w.length)
    (hw : fits r w) :
    ((sumset w A).card:ℝ) ≤ (A.card:ℝ) * ((dilates 1 1 A A).card / (A.card:ℝ)) ^
      (r + 13 * √((w.length:ℝ)*r) + (76+3*(bits w.length:ℝ))*w.length : ℝ) := by
  apply to_power w hA
  have hc := Anchor.constant_bound true hk r
  simp only [Anchor.coeff,if_true,one_mul] at hc
  have h := transfer w hA hw (by unfold Anchor.paperError; positivity) hc
  unfold Anchor.paperError at h
  unfold bits
  linarith only [h]

def sharpExponent (k : ℕ) (b x : ℝ) :=
  37*(k:ℝ) + (k:ℝ)*bits k/x + (3*(bits k:ℝ)+18*b)*exp x

private theorem log_sharp (w : List ℤ) (hA : A.Nonempty) (hk : 0 < w.length)
    (hr : 0 < r) (hw : fits r w) {x : ℝ} (hx : 0 < x) {b : ℝ} (hb : (r:ℝ) ≤ b) :
    log (sumset w A).card ≤ log A.card + sharpExponent w.length b x * spread A := by
  refine (transfer w hA hw (by unfold Anchor.nearCost; positivity)
    (Anchor.near_bound hk hr hx)).trans ?_
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (spread_nonneg A hA)
  unfold Anchor.nearCost sharpExponent bits
  linarith only [mul_le_mul_of_nonneg_right hb (exp_pos x).le]

/-- The second set estimate on page 9 of v1. -/
theorem cardinality_sharp (w : List ℤ) (hA : A.Nonempty) (hk : 0 < w.length)
    (hr : 0 < r) (hw : fits r w) {x : ℝ} (hx : 0 < x) :
    ((sumset w A).card:ℝ) ≤ (A.card:ℝ) * ((dilates 1 1 A A).card / (A.card:ℝ)) ^
      sharpExponent w.length r x :=
  to_power w hA (log_sharp w hA hk hr hw hx le_rfl)

/-- The original signed range, including both endpoints. -/
def inclusive (k : ℕ) (w : List ℤ) := ∀ a ∈ w, a.natAbs ≤ 2^k

theorem fits_succ {w : List ℤ} (hw : inclusive k w) : fits (k+1) w := by
  intro a ha
  exact (hw a ha).trans_lt (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (by omega))

theorem cardinality_inclusive (w : List ℤ) (hA : A.Nonempty) (hk : 0 < w.length)
    (hw : inclusive w.length w) {x : ℝ} (hx : 0 < x) :
    ((sumset w A).card:ℝ) ≤ (A.card:ℝ) * ((dilates 1 1 A A).card / (A.card:ℝ)) ^
      sharpExponent w.length ((w.length:ℝ)+1) x := by
  simpa only [Nat.cast_succ] using cardinality_sharp w hA hk (Nat.succ_pos _) (fits_succ hw) hx

/-- One absolute constant for every k ≥ 3, group, set and signed list.
The smaller range r ≤ k in the original Theorem 3 is included. -/
theorem cardinality_near_linear :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 3 ≤ k → ∀ (G : Type) [AddCommGroup G]
      (A : Finset G), A.Nonempty → ∀ w : List ℤ, w.length = k → inclusive k w →
      ((sumset w A).card:ℝ) ≤ (A.card:ℝ) * ((dilates 1 1 A A).card / (A.card:ℝ)) ^
        (C * ((k:ℝ) * log k / log (log (3 * (k:ℝ))))) := by
  obtain ⟨C,hC,h⟩ := exists_rate_bound
  refine ⟨C,hC,?_⟩
  intro k hk G inst A hA w hw hi
  obtain ⟨x,hx,hb⟩ := h k hk
  apply to_power w hA
  have ht := log_sharp w hA (by omega) (Nat.succ_pos _) (fits_succ hi) hx
    (show ((k+1:ℕ):ℝ) ≤ (k:ℝ)+1 by simp)
  rw [hw] at ht
  exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (spread_nonneg A hA)))

/-- The last sentence of Theorem 3 in the original strict bit convention. -/
theorem cardinality_small_bits :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 3 ≤ k → ∀ (G : Type) [AddCommGroup G]
      (A : Finset G), A.Nonempty → ∀ w : List ℤ, w.length = k →
      ∀ r : ℕ, r ≤ k → fits r w →
      ((sumset w A).card:ℝ) ≤ (A.card:ℝ) * ((dilates 1 1 A A).card / (A.card:ℝ)) ^
        (C * ((k:ℝ) * log k / log (log (3 * (k:ℝ))))) := by
  obtain ⟨C,hC,h⟩ := cardinality_near_linear
  refine ⟨C,hC,?_⟩
  intro k hk G inst A hA w hw r hr hs
  exact h k hk G A hA w hw fun a ha =>
    (hs a ha).le.trans (Nat.pow_le_pow_right (by decide) hr)

/-- The threshold depends only on the fixed bit ratio and the error tolerance. -/
theorem cardinality_uniform (D : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ (G : Type) [AddCommGroup G] (A : Finset G), A.Nonempty →
      ∀ w : List ℤ, w.length = k → ∀ r : ℕ, 0 < r → (r:ℝ) ≤ D*k+1 → fits r w →
      ((sumset w A).card:ℝ) ≤ (A.card:ℝ) * ((dilates 1 1 A A).card / (A.card:ℝ)) ^
        ((1 / log 2 + δ) * scaleRate k) := by
  filter_upwards [eventually_gt_atTop 0, eventually_tune_pos, eventually_scaleRate_pos,
    (tendsto_sharp_ratio D).eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))]
    with k hk hx hs hb
  intro G inst A hA w hw r hr hd hf
  apply to_power w hA
  have ht := log_sharp w hA (hw.symm ▸ hk) hr hf hx hd
  rw [hw] at ht
  exact ht.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right ((div_lt_iff₀ hs).mp hb).le (spread_nonneg A hA)))

theorem cardinality_endpoint {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ (G : Type) [AddCommGroup G] (A : Finset G), A.Nonempty →
      ∀ w : List ℤ, w.length = k → (∀ a ∈ w, a.natAbs ≤ 2^k) →
      ((sumset w A).card:ℝ) ≤ (A.card:ℝ) * ((dilates 1 1 A A).card / (A.card:ℝ)) ^
        ((1 / log 2 + δ) * ((k:ℝ)*log k / log (log k))) := by
  filter_upwards [cardinality_uniform 1 hδ] with k h
  intro G inst A hA w hw hi
  exact h G A hA w hw (k+1) (Nat.succ_pos _) (by simp) (fits_succ hi)

end
end Projections.Dilate.Many
