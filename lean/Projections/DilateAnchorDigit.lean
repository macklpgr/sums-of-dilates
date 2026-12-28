import Projections.DilateAnchorScale
import Projections.DilateHadDigit

namespace Projections.Dilate.Anchor

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist Projections.Dilate.Many


theorem add_many (P N : Dist G) {w : List ℤ} {t : ℕ} {c : ℝ}
    (h : ∀ e : ℤ, e.natAbs < 2^t → Had.gain N (P.sc e) ≤ c)
    (hw : Many.fits t w) :
    (roll P N w).H ≤ N.H+w.length*c := by
  induction w with
  | nil => simp [roll]
  | cons z w ih =>
    obtain ⟨ha,ht⟩ := fits_cons.mp hw
    have hg := h z ha
    unfold Had.gain at hg
    have e := H_cv_mono N (roll P (point 0) w) (P.sc z)
    rw [← roll_left,cv_zero,cv_comm _ (P.sc _)] at e
    rw [roll,List.length_cons,Nat.cast_succ]
    linarith only [ih ht,e,hg]

theorem single (P Q : Dist G) {n t : ℕ} (a : ℤ) (ha : a.natAbs < 2^t) :
    let N := Z P Q (2^t*n)
    let c := 2*(2:ℝ)^t*((Z P Q (n+1)).H - (Z P Q n).H)
    Had.gain N (P.sc a) ≤ c ∧ Had.gain N (Q.sc a) ≤ c := by
  have h₁ := Had.reserve_noise P Q n (2^t) a 0 ha (by simp)
  have h₂ := Had.reserve_noise P Q n (2^t) 0 a (by simp) ha
  rw [Z_rep,sc_zero,cv_zero] at h₁
  rw [Z_rep,sc_zero,zero_cv] at h₂
  push_cast at h₁ h₂
  exact ⟨h₁,h₂⟩

variable {m : Bool} {k r : ℕ} {ε : ℝ} {P Q : Dist G} {l : Terms G}


def bits (u t : ℕ) := 1 + (u+t) + t

theorem Strong.digits (h : Strong m k r ε P Q l) (hk : 0 < k) (he : 0 < ε)
    (hc : 0 < C m k r) {u t : ℕ} (hu : k ≤ 2^u) (ht : 4*(2:ℝ)^bits u t*ε ≤ 1)
    (hj : toll k (bits u t) ≤ C m k r) {w : List ℤ} (hw : Many.fits t w) (hl : w.length = k) :
    let N := Z P Q (2^bits u t)
    (roll P N w).H ≤ N.H + 4*D m P Q ∧ (roll Q N w).H ≤ N.H + 4*D m P Q := by
  have hb : u+t ≤ bits u t := by unfold bits; omega
  have h₁ : 4*(2:ℝ)^(u+t)*ε ≤ 1 := by
    refine le_trans ?_ ht
    gcongr
    norm_num
  have h₂ : toll k (u+t) ≤ C m k r := by
    refine le_trans ?_ hj
    unfold toll
    gcongr
  let n := 2 * 2^(u+t)
  let c := 2*(2:ℝ)^t*((Z P Q (n+1)).H - (Z P Q n).H)
  have hg := h.single_step hk he hc (u+t) h₁ h₂
  have hn : 2^(bits u t) = 2^t*n := by
    rw [bits,pow_add,pow_add 2 1,pow_one]
    exact Nat.mul_comm .. 
  have hs : w.length * c ≤ 4*D m P Q := by
    rw [hl]
    have ha : (k:ℝ) ≤ 2^u := by exact_mod_cast hu
    have hm : 0 ≤ (Z P Q (n+1)).H - (Z P Q n).H := sub_nonneg.mpr (Z_mono _ _ (by omega))
    apply le_trans (mul_le_mul_of_nonneg_right ha (show 0 ≤ c by unfold c; positivity))
    dsimp only at hg
    rw [pow_add] at hg
    unfold c n
    linarith only [hg]
  dsimp only
  rw [hn]
  exact ⟨(add_many P _ (c:=c) (fun e he' => (single P Q e he').1) hw).trans
    (add_le_add le_rfl hs),(add_many Q _ (c:=c) (fun e he' => (single P Q e he').2) hw).trans
    (add_le_add le_rfl hs)⟩

end
end Projections.Dilate.Anchor

