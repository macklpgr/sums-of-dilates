import Projections.DilateAnchorSharp

namespace Projections.Dilate.Anchor

open Real Projections.Dilate.Dist Projections.Dilate.Many
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] {m : Bool} {k r : ℕ}
  {ε : ℝ} {P Q : Dist G} {l : Terms G}

/-- Adding the two reflected summands separately costs at most 2d each. -/
theorem initial (P Q : Dist G) (m : Bool) :
    (Z P Q 1).H - M P Q ≤ 5 * D m P Q := by
  rw [Z, rep_one, noise, sc_cv]
  have h₁ := H_cv_mono P Q (P.sc (-1))
  have h₂ := H_cv_mono Q P (Q.sc (-1))
  rw [cv_comm Q P] at h₂
  have h₃ := self_le P Q
  have h₄ := self_le Q P
  rw [d_comm Q] at h₄
  unfold self at h₃ h₄
  have h₅ : (P.cv Q).H = M P Q + d P Q := by unfold d; ring
  linarith only [h₁,h₂,h₃,h₄,h₅,d_le_D m P Q,H_cv_split (P.cv Q) (P.sc (-1)) (Q.sc (-1))]

/-- The geometric upper bound for one more doubling. -/
def envelope (k : ℕ) (L : ℝ) (i : ℕ) :=
  (1 + 41*((k:ℝ)/L)) * (1 + (k:ℝ)/L)^i

theorem envelope_mono {L : ℝ} (hc : 0 < L) (k : ℕ) {i j : ℕ} (h : i ≤ j) :
    envelope k L i ≤ envelope k L j := by
  unfold envelope
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (le_add_of_nonneg_right (by positivity)) h) (by positivity)

theorem Strong.envelope_bound (h : Strong m k r ε P Q l)
    (hk : 0 < k) (he : 0 < ε) (hc : 0 < C m k r)
    (j : ℕ) (ht : 4*(2:ℝ)^j*ε ≤ 1) :
    let N := Z P Q (2^j)
    let B := D m P Q * envelope k (C m k r) j
    (C m k r + 36*k)*D m P Q + k*(N.H-M P Q) ≤ C m k r * B ∧
    D m N N ≤ B ∧ N.H-M P Q ≤ 5*D m P Q + j*B := by
  dsimp only
  suffices aux : (C m k r + 36*k)*D m P Q + k*((Z P Q (2^j)).H-M P Q) ≤
      C m k r * (D m P Q * envelope k (C m k r) j) ∧
      (Z P Q (2^j)).H-M P Q ≤ 5*D m P Q + j*(D m P Q * envelope k (C m k r) j) by
    have hb := h.bound hk he hc (by positivity : 0 < 2^j) (by push_cast; exact ht)
    exact ⟨aux.1, le_of_mul_le_mul_left (hb.trans aux.1) hc, aux.2⟩
  induction j with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, add_zero]
    have eq : C m k r * (D m P Q * envelope k (C m k r) 0) = (C m k r + 41*k)*D m P Q := by
      unfold envelope
      field_simp
    rw [eq]
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left (initial P Q m) (Nat.cast_nonneg k : (0:ℝ) ≤ k)],
      initial P Q m⟩
  | succ i ih =>
    have ht' : 4*(2:ℝ)^i*ε ≤ 1 := by
      refine le_trans ?_ ht
      gcongr <;> norm_num
    obtain ⟨ha,hs⟩ := ih ht'
    have hb := h.bound hk he hc (by positivity : 0 < 2^i) (by push_cast; exact ht')
    have hd := (d_le_D m _ _).trans (le_of_mul_le_mul_left (hb.trans ha) hc)
    rw [d,M,← Z_add,← two_mul,← pow_succ'] at hd
    have eq : C m k r * (D m P Q * envelope k (C m k r) (i+1)) =
        (C m k r + k) * (D m P Q * envelope k (C m k r) i) := by
      unfold envelope
      rw [pow_succ]
      field_simp
    rw [eq, Nat.cast_succ]
    have hm := mul_le_mul_of_nonneg_left (envelope_mono hc k (Nat.le_succ i)) h.pos.le
    constructor
    · linarith only [ha,mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    · linarith only [hs,hd,hm,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg i : (0:ℝ) ≤ i)]

/-- A whole signed digit costs at most twice the allowance for one doubling. -/
theorem Strong.digit_bound (h : Strong m k r ε P Q l) (hk : 0 < k) (he : 0 < ε)
    (hc : 0 < C m k r) {u t : ℕ} (hu : k ≤ 2^u) (ht : 8*(2:ℝ)^(bits u t+t)*ε ≤ 1)
    {w : List ℤ} (hw : Many.fits t w) (hl : w.length = k) :
    let N := Z P Q (2^bits u t)
    (roll P N w).H ≤ N.H + 2*(D m P Q * envelope k (C m k r) (bits u t+t)) ∧ (roll Q N w).H ≤ N.H + 2*(D m P Q * envelope k (C m k r) (bits u t+t)) := by
  have hb : u+t ≤ bits u t + t := by unfold bits; omega
  have h₁ : 4*(2:ℝ)^(u+t)*ε ≤ 1 := by
    refine le_trans ?_ ht
    gcongr <;> norm_num
  have hd := (d_le_D m _ _).trans ((h.envelope_bound hk he hc (u+t) h₁).2.1.trans
    (mul_le_mul_of_nonneg_left (envelope_mono hc k hb) h.pos.le))
  rw [d,M,← Z_add,← two_mul] at hd
  have hg := Z_inc P Q (2^(u+t)) 1
  push_cast at hg
  let n := 2 * 2^(u+t)
  let c := 2*(2:ℝ)^t*((Z P Q (n+1)).H - (Z P Q n).H)
  have hn : 2^(bits u t) = 2^t*n := by
    rw [bits,pow_add,pow_add 2 1,pow_one]
    exact Nat.mul_comm ..
  have hs : w.length * c ≤ 2*(D m P Q * envelope k (C m k r) (bits u t+t)) := by
    rw [hl]
    have ha : (k:ℝ) ≤ 2^u := by exact_mod_cast hu
    have hm : 0 ≤ (Z P Q (n+1)).H - (Z P Q n).H := sub_nonneg.mpr (Z_mono _ _ (by omega))
    apply le_trans (mul_le_mul_of_nonneg_right ha (show 0 ≤ c by unfold c; positivity))
    rw [pow_add] at hg
    unfold c n
    linarith only [hg,hd]
  dsimp only
  rw [hn]
  exact ⟨(add_many P _ (c:=c) (fun e he' => (single P Q e he').1) hw).trans
    (add_le_add le_rfl hs),(add_many Q _ (c:=c) (fun e he' => (single P Q e he').2) hw).trans
    (add_le_add le_rfl hs)⟩

end
end Projections.Dilate.Anchor
