import Projections.DilateEnvelope
import Projections.DilateScaling

namespace Projections.Dilate.Anchor

open Real Projections.Dilate.Dist Projections.Dilate.Many
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] {m : Bool} {k r : ℕ}
  {ε : ℝ} {P Q : Dist G} {l : Terms G}

/-- Sum the digit and scaling costs, retaining the dependence between
the low digit and the remaining digits of each input. -/
private theorem radix_sum (P N : Dist G) {t k l : ℕ} {c b : ℝ}
    (hscl : (N.cv (N.sc (-(2:ℤ)^t))).H - N.H ≤ b)
    (hd : ∀ e : List ℤ, fits t e → e.length = k → (roll P N e).H ≤ N.H + c)
    {w : List ℤ} (hw : fits (t*l) w) (hk : w.length = k) :
    (roll P N w).H ≤ N.H + l * (b + c) := by
  induction l generalizing w with
  | zero =>
    have hz : roll P N w = N := by
      clear hk
      induction w with
      | nil => rfl
      | cons z w ih =>
        obtain ⟨hz,ht⟩ := fits_cons.mp hw
        rw [mul_zero,pow_zero] at hz
        rw [roll,ih ht,show z = 0 by omega,sc_zero,zero_cv]
    simp [hz]
  | succ l ih =>
    obtain ⟨e,a,W,he,ha,h₁,h₂,hf,hs,hw'⟩ := radix P N hw
    have hp := relay W N Prod.fst Prod.snd (-(2:ℤ)^t)
    rw [hf,hs,hw',cv_comm _ N,← roll_left,cv_zero] at hp
    specialize ih h₂ (ha.trans hk)
    have hz := H_cv_mono N (roll P (point 0) e) (N.sc (-(2:ℤ)^t))
    rw [← roll_left,cv_zero] at hz
    rw [Nat.cast_succ]
    linarith only [hp,ih,hz,hd e h₁ (he.trans hk),hscl]

theorem Strong.estimate (h : Strong m k r ε P Q l) (hk : 0 < k)
    (he : 0 < ε) (hc : 0 < C m k r) {u t s : ℕ} (hu : k ≤ 2^u)
    (ht : 8*(2:ℝ)^(bits u t+t)*ε ≤ 1) (hr : r ≤ t*s) :
    C m k r - ε ≤ 5 + (bits u t + s*(coeff m*(t+1)+2)) * envelope k (C m k r) (bits u t+t) := by
  let j := bits u t
  let N := Z P Q (2^j)
  let B := D m P Q * envelope k (C m k r) (j+t)
  have hs : Many.fits (t*s) (l.map Prod.fst) := fun a ha =>
    (h.fits a ha).trans_le (Nat.pow_le_pow_right (by decide) hr)
  have ht' : 4*(2:ℝ)^j*ε ≤ 1 := by
    refine le_trans ?_ ht
    gcongr <;> norm_num
    exact Nat.le_add_right j t
  obtain ⟨ha,hd,hsz⟩ := h.envelope_bound hk he hc j ht'
  have hi := h.scaling hk he hc j t ht ((D_nonneg ..).trans hd) hd ha
  have heq : D m P Q * envelope k (C m k r) j * (1+(k:ℝ)/C m k r)^t = B := by
    unfold B envelope
    rw [pow_add]
    ring
  rw [heq] at hi
  have h₁ := radix_sum (t:=t) (k:=k) (l:=s) (c:=2*B) P N hi
    (fun _ hw hl => (h.digit_bound hk he hc hu ht hw hl).1) hs (by rw [List.length_map,h.len])
  have h₂ := radix_sum (t:=t) (k:=k) (l:=s) (c:=2*B) Q N hi
    (fun _ hw hl => (h.digit_bound hk he hc hu ht hw hl).2) hs (by rw [List.length_map,h.len])
  obtain ⟨hp,hq⟩ := covers P Q (by positivity : 0 < 2^j)
  have hu₁ := use_noise P Q N (w:=l.map Prod.fst) hp hq
  have hu₂ := use_noise Q P N (w:=l.map Prod.fst) hq hp
  rw [M_comm Q] at hu₂
  have hm : (j:ℝ)*(D m P Q * envelope k (C m k r) j) ≤ j*B :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (envelope_mono hc k (Nat.le_add_right j t)) h.pos.le) (Nat.cast_nonneg j)
  apply le_of_mul_le_mul_right _ h.pos
  change (C m k r - ε) * D m P Q ≤ (5 + ((j:ℝ) + s*(coeff m*(t+1)+2)) *
    envelope k (C m k r) (j+t)) * D m P Q
  rw [add_mul, mul_assoc, mul_comm (envelope ..)]
  change N.H-M P Q ≤ _ at hsz
  linarith only [h.good, replace P Q l, price_nn P Q l, hu₁,hu₂,h₁,h₂,hsz,hm]

/-- The implicit inequality for the Lean extremum. Its auxiliary penalty is
six and the charge uses a sum. These choices account for the constants here. -/
theorem implicit_bound (m : Bool) {k r u s t : ℕ} (hk : 0 < k) (hu : k ≤ 2^u)
    (hr : r ≤ t*s) (hc : 0 < C m k r) :
    C m k r ≤ 6 + ((bits u t:ℝ) + s*(coeff m*(t+1)+2)) * envelope k (C m k r) (bits u t+t) := by
  let ε := min (C m k r) (1/(8*(2:ℝ)^(bits u t+t)))
  have hp : 0 < ε := by unfold ε; positivity
  have ht : 8*(2:ℝ)^(bits u t+t)*ε ≤ 1 :=
    (le_div_iff₀' (by positivity : 0 < 8*(2:ℝ)^(bits u t+t))).mp (min_le_right ..)
  have he : ε ≤ 1 := by
    refine le_trans (min_le_right ..) ?_
    rw [div_le_iff₀ (by positivity : 0 < 8*(2:ℝ)^(bits u t+t))]
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=bits u t+t)]
  obtain ⟨F,i,P,Q,l,h⟩ := choose_pair hp (min_le_left ..)
  linarith only [h.estimate hk hp hc hu ht hr,he]

end
end Projections.Dilate.Anchor
