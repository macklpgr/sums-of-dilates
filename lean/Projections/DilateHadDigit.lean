import Projections.DilateHadSplit

/-! # Charging a signed digit against the gain of one full noise copy -/
noncomputable section
namespace Projections.Dilate.Had
open Projections.Dilate.Dist ExactShin
open scoped Classical
variable {G : Type} [AddCommGroup G]

lemma reserve {N P : Dist G} {c : ℝ} (hc : 0 ≤ c)
    (hp : gain N P ≤ c) (hn : gain N (P.sc (-1)) ≤ c)
    (B : ℕ) (a : ℤ) (ha : a.natAbs ≤ B) :
    gain (N.rep B) (P.sc a) ≤ B*c := by
  induction B generalizing a with
  | zero =>
    have he : a = 0 := by omega
    rw [he,sc_zero,gain,cv_zero,sub_self,Nat.cast_zero,zero_mul]
  | succ B ih =>
    obtain ⟨b,t,hb,ht,he⟩ : ∃ b t : ℤ,
        b.natAbs ≤ B ∧ (t = -1 ∨ t = 0 ∨ t = 1) ∧ a = b+t := by
      by_cases h : a = 0
      · exact ⟨0,0,by simp,Or.inr (Or.inl rfl),by omega⟩
      by_cases h' : 0 < a
      · exact ⟨a-1,1,by omega,Or.inr (Or.inr rfl),by omega⟩
      exact ⟨a+1,-1,by omega,Or.inl rfl,by omega⟩
    have hg : gain N (P.sc t) ≤ c := by
      rcases ht with rfl|rfl|rfl
      · exact hn
      · simpa only [sc_zero,gain,cv_zero,sub_self] using hc
      rw [sc_one]; exact hp
    rw [he,rep_succ,Nat.cast_succ,add_mul,one_mul]
    exact (gain_add _ _ _ _ _).trans (add_le_add (ih b hb) hg)

lemma add_gain (N P Q : Dist G) :
    gain N (P.cv Q) ≤ gain N P + gain N Q := by
  have h := gain_extra N P Q
  unfold gain at *
  rw [← cv_assoc]
  linarith

lemma reserve_noise (P Q : Dist G) (n B : ℕ) (a b : ℤ)
    (ha : a.natAbs < B) (hb : b.natAbs < B) :
    gain ((Z P Q n).rep B) ((P.sc a).cv (Q.sc b)) ≤
      2*B*((Z P Q (n+1)).H - (Z P Q n).H) := by
  let N := Z P Q n
  let V := P.cv Q
  let c := gain N (noise P Q)
  have hc : 0 ≤ c := sub_nonneg.mpr (H_cv_left ..)
  have hs (U W : Dist G) : gain N U ≤ gain N (U.cv W) := by
    unfold gain
    rw [← cv_assoc]
    exact sub_le_sub (H_cv_left ..) le_rfl
  have h₁ : gain N V ≤ c := hs V (V.sc (-1))
  have h₂ : gain N (V.sc (-1)) ≤ c := by
    change gain N (V.sc (-1)) ≤ gain N (V.cv (V.sc (-1)))
    rw [cv_comm V]
    exact hs _ _
  unfold V at h₁ h₂
  rw [sc_cv] at h₂
  have hp := reserve hc ((hs P Q).trans h₁) ((hs _ _).trans h₂) B a ha.le
  rw [cv_comm P Q] at h₁
  rw [cv_comm (P.sc _) (Q.sc _)] at h₂
  have hq := reserve hc ((hs Q P).trans h₁) ((hs _ _).trans h₂) B b hb.le
  apply (add_gain ..).trans
  change _ ≤ 2*B*c
  linarith only [hp,hq]

lemma rep_times (N : Dist G) (n m : ℕ) : (N.rep n).rep m = N.rep (n*m) := by
  induction m with
  | zero => rw [Nat.mul_zero,rep_zero,rep_zero]
  | succ m ih => rw [rep_succ,ih,Nat.mul_succ,rep_add]

end Projections.Dilate.Had
