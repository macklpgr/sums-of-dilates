import Projections.DilateManyDigits

namespace Projections.Dilate.Many

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist


theorem cover_digit (P : Dist G) {a : ℤ} (ha : a.natAbs < 2) :
    ∃ V : Dist G, noise P P = (P.sc a).cv V := by
  obtain rfl|rfl|rfl : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  · exact ⟨(P.sc (-1)).cv (P.cv P),by rw [noise,sc_cv,cv_comm,cv_assoc]⟩
  · exact ⟨noise P P,by rw [sc_zero,zero_cv]⟩
  · exact ⟨P.cv ((P.cv P).sc (-1)),by rw [noise,sc_one,cv_assoc]⟩

theorem cover (P : Dist G) {w : List ℤ} (h : fits 1 w) {m : ℕ} (hm : w.length ≤ m) :
    ∃ V : Dist G, Z P P m = (roll P (point 0) w).cv V := by
  induction w generalizing m with
  | nil => exact ⟨Z P P m,(zero_cv _).symm⟩
  | cons a w ih =>
    obtain ⟨ha,ht⟩ := fits_cons.mp h
    rw [List.length_cons] at hm
    obtain ⟨v,hv⟩ := cover_digit P ha
    obtain ⟨u,hu⟩ := ih ht (show w.length ≤ m-1 by omega)
    refine ⟨v.cv u,?_⟩
    conv_lhs => rw [show m = 1+(m-1) by omega,Z_add,hu]
    rw [roll,show Z P P 1 = noise P P from rep_one _,hv,cv_assoc,cv_left_comm v,cv_assoc]

theorem digit_fee (P : Dist G) {w : List ℤ} {m : ℕ} (h : fits 1 w) (hm : w.length ≤ m) :
    let N := Z P P m
    ((roll P N w).cv (N.sc (-2))).H ≤ N.H + 7*d N N := by
  let N := Z P P m
  obtain ⟨V,hV⟩ := cover P h hm
  have e : roll P N w = N.cv (roll P (point 0) w) := by rw [← roll_left,cv_zero]
  have he : (N.cv (roll P (point 0) w)).H ≤ (N.cv N).H := by
    conv_rhs => arg 1; arg 2; rw [show N = _ from hV]
    rw [← cv_assoc]
    exact H_cv_left _ _
  have hd : (N.cv N).H = d N N + N.H := by unfold d M; ring
  change ((roll P N w).cv (N.sc (-2))).H ≤ _
  rw [e]
  change _ ≤ N.H + 7*d N N
  linarith only [he,hd,twice N N,H_cv_mono N (roll P (point 0) w) (N.sc (-2))]

theorem roll_bound (P : Dist G) {r m : ℕ} {w : List ℤ} (h : fits r w) (hm : w.length ≤ m) :
    let N := Z P P m
    (roll P N w).H ≤ N.H + 7*r*d N N := by
  let N := Z P P m
  induction r generalizing w with
  | zero =>
    have hz : roll P N w = N := by
      clear hm
      induction w with
      | nil => rfl
      | cons z w ih =>
        obtain ⟨hz,ht⟩ := fits_cons.mp h
        rw [pow_zero] at hz
        rw [roll,ih ht,show z = 0 by omega,sc_zero,zero_cv]
    change (roll P N w).H ≤ N.H + 7*(0:ℕ)*d N N
    simp [hz]
  | succ r ih =>
    obtain ⟨e,a,W,he,ha,h₁,h₂,hf,hs,hw⟩ := digit_pair P N h
    have hp := relay W N Prod.fst Prod.snd (-2)
    rw [hf,hs,hw,cv_comm _ N,← roll_left,cv_zero] at hp
    have hu := digit_fee P h₁ (he.le.trans hm)
    specialize ih h₂ (ha.le.trans hm)
    dsimp only at ih hu ⊢
    rw [Nat.cast_succ]
    linarith only [hp,hu,ih]

end
end Projections.Dilate.Many

