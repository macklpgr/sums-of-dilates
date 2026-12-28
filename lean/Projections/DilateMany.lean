import Projections.DilateExtreme
import Projections.DilateTensor
import Projections.DilateSplitInd

namespace Projections.Dilate.Many

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist


/-! We charge each input against a common reference law. The reference also
appears in the target at coefficient one, so conditioning costs its own
entropy loss exactly once and this cancels after centring. -/

abbrev Terms (α : Type) := List (ℤ × Dist α)

def mix (B : Dist G) : Terms G → Dist G
  | [] => B
  | (a,P)::l => (P.sc a).cv (mix B l)

def fee (c : Dist G → ℝ) : Terms G → ℝ
  | [] => 0
  | (_,P)::l => c P + fee c l

def cost (Q : Dist G) := fee (d Q)

def gain (Q : Dist G) (l : Terms G) := (mix Q l).H - Q.H

def small (r : ℕ) (l : Terms G) := ∀ z ∈ l, z.1.natAbs < 2^r

def applyTo (f : Dist α → Dist β) (l : Terms α) : Terms β :=
  l.map (fun z => (z.1,f z.2))

omit [AddCommGroup G] in
theorem small_cons {a : ℤ} {P : Dist G} {l : Terms G} {r : ℕ} :
    small r ((a,P)::l) ↔ a.natAbs < 2^r ∧ small r l := by
  simp [small]

omit [AddCommGroup G] [AddCommGroup F] in
theorem small_apply {r : ℕ} {l : Terms G} {f : Dist G → Dist F} (h : small r l) :
    small r (applyTo f l) := by
  intro z hz
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
  exact h w hw

theorem mix_left (B R : Dist G) (l : Terms G) : mix (R.cv B) l = R.cv (mix B l) := by
  induction l with
  | nil => rfl
  | cons z l ih => rw [mix,mix,ih,cv_left_comm]

theorem cost_nn (Q : Dist G) (l : Terms G) : 0 ≤ cost Q l := by
  induction l with
  | nil => exact le_rfl
  | cons z l ih => exact add_nonneg (d_nonneg _ _) ih

theorem cost_self (Q : Dist G) (l : Terms G) :
    l.length * d Q Q ≤ 3 * cost Q l := by
  induction l with
  | nil => simp [cost,fee]
  | cons z l ih =>
    have hd : d Q Q ≤ 3 * d Q z.2 := by
      rw [d,M]
      linarith only [double_le Q z.2]
    rw [List.length_cons,Nat.cast_succ]
    change _ ≤ 3 * (d Q z.2 + cost Q l)
    linarith only [hd,ih]

theorem crude_gain (Q : Dist G) {l : Terms G} {r : ℕ} (hl : small r l) :
    gain Q l ≤ (14+12*r) * cost Q l := by
  induction l with
  | nil => simp [gain,cost,mix,fee]
  | cons z l ih =>
    obtain ⟨ha,ht⟩ := small_cons.mp hl
    have h := crude_target Q z.2 (show (1:ℤ).natAbs < 2^(r+1) from Nat.one_lt_pow (by omega) (by decide))
      (show z.1.natAbs < 2^(r+1) from ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [sc_one, Nat.cast_succ] at h
    have e := H_cv_mono Q (mix (point 0) l) (z.2.sc z.1)
    rw [← mix_left,cv_zero,cv_comm _ (z.2.sc _)] at e
    specialize ih ht
    unfold gain at *
    rw [mix]
    change _ ≤ _ * (d Q z.2 + cost Q l)
    linarith only [h,e,ih,H_left' Q z.2]

end
end Projections.Dilate.Many

