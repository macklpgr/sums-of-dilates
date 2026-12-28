import Projections.DilateAnchorNoise
import Projections.DilateDyad
import Projections.DilateButter

namespace Projections.Dilate.Anchor

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist Projections.Dilate.Many

theorem radix (P N : Dist G) {r t : ℕ} {w : List ℤ} (hw : fits (t*(r+1)) w) :
    ∃ (e a : List ℤ) (W : Dist (G × G)),
       e.length = w.length ∧ a.length = w.length ∧ fits t e ∧ fits (t*r) a ∧
       W.map Prod.fst = roll P N e ∧ W.map Prod.snd = roll P (point 0) a ∧
       W.map (fun z => z.1 - (-((2:ℤ)^t)) • z.2) = roll P N w := by
  induction w with
  | nil =>
    refine ⟨[],[],N.prod (point 0),rfl,rfl,by simp [fits],by simp [fits],
      map_fst _ _,map_snd _ _,?_⟩
    ext t
    simp [roll,ev_prod,ev_point,ev_map]
  | cons z w ih =>
    obtain ⟨hz,ht⟩ := fits_cons.mp hw
    obtain ⟨e,a,W,he,ha,h₁,h₂,hf,hs,hw'⟩ := ih ht
    rw [pow_mul] at hz
    obtain ⟨x,y,hx,hy,ez⟩ := split_digit (by exact Nat.one_le_pow _ _ (by decide) : 1 ≤ 2^t) hz
    rw [← pow_mul] at hy
    let V := (P.prod W).map (fun t => (x • t.1+t.2.1,y • t.1+t.2.2))
    refine ⟨x::e,y::a,V,by simp [he],by simp [ha],fits_cons.mpr ⟨hx,h₁⟩,
      fits_cons.mpr ⟨hy,h₂⟩,?_,?_,?_⟩
    · rw [roll,← hf]
      ext t
      simp only [V,ev_cv,ev_prod,ev_sc,ev_map]
    · rw [roll,← hs]
      ext t
      simp only [V,ev_cv,ev_prod,ev_sc,ev_map]
    · rw [roll,← hw',ez]
      ext t
      simp only [V,ev_cv,ev_prod,ev_sc,ev_map]
      apply ev_congr
      intro u _
      apply ev_congr
      intro v _
      congr 1
      push_cast
      rw [add_zsmul,mul_zsmul,neg_smul,neg_smul,sub_neg_eq_add,sub_neg_eq_add,smul_add]
      abel

def coeff (m : Bool) : ℝ := if m then 1 else 2

theorem coeff_nn (m : Bool) : 0 ≤ coeff m := by cases m <;> norm_num [coeff]

theorem pay_dyadic (N : Dist G) (m : Bool) (t : ℕ) :
    (N.cv (N.sc (-(2:ℤ)^t))).H ≤ N.H + (coeff m*t+188)*D m N N := by
  cases m with
  | false =>
    rw [coeff,if_neg (by decide),D_false]
    have h := dyadic_independent_minus t N N
    rw [show M N N = N.H by unfold M; ring] at h
    exact h
  | true =>
    rw [coeff,if_pos rfl,one_mul]
    have h := dyadic_minus t N N
    unfold M at h
    linarith only [h,D_nonneg true N N]

theorem blocks (P N : Dist G) (m : Bool) {t k l : ℕ} {c : ℝ}
    (hd : ∀ e : List ℤ, fits t e → e.length = k → (roll P N e).H ≤ N.H + c)
    {w : List ℤ} (hw : fits (t*l) w) (hk : w.length = k) :
    (roll P N w).H ≤ N.H + l * ((coeff m*t+188)*D m N N + c) := by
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
    linarith only [hp,ih,hz,hd e h₁ (he.trans hk),pay_dyadic N m t]

end
end Projections.Dilate.Anchor

