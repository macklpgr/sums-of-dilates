import Projections.DilateHadGrowth

/-! # Paying for the last partial doubling using diminishing increments -/
noncomputable section
namespace Projections.Dilate.Had
open Projections.Dilate.Dist ExactShin
open scoped Classical
variable {G : Type} [AddCommGroup G]

variable {P Q : Dist G} {C : ℝ} {k i j : ℕ}

def bump (P Q : Dist G) (n : ℕ) := (Z P Q (n+1)).H - (Z P Q n).H

lemma antitone (P Q : Dist G) : Antitone (bump P Q) := by
  intro i j hij
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hij
  simp only [bump,Z,rep_succ,rep_add]
  exact Dist.H_cv_mono .. 

lemma low (P Q : Dist G) (n m : ℕ) :
    (m:ℝ)*bump P Q (n+m) ≤ (Z P Q (n+m)).H - (Z P Q n).H := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,← Nat.add_assoc]
    have h := mul_le_mul_of_nonneg_left (antitone P Q (Nat.le_succ (n+m)))
      (Nat.cast_nonneg (α:=ℝ) (m+1))
    rw [Nat.cast_succ] at h
    have e : bump P Q (n+m) = (Z P Q (n+m+1)).H - (Z P Q (n+m)).H := rfl
    linarith only [ih,h,e]

lemma high (P Q : Dist G) (n m : ℕ) :
    (Z P Q (n+m)).H - (Z P Q n).H ≤ (m:ℝ)*bump P Q n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,← Nat.add_assoc]
    have h := antitone P Q (Nat.le_add_right n m)
    have e : bump P Q (n+m) = (Z P Q (n+m+1)).H - (Z P Q (n+m)).H := rfl
    linarith only [ih,h,e]

lemma bump_bound (h : IndControl P Q C (2^(6*k))) (hk : 10 ≤ k)
    (hc : (2:ℝ)^k ≤ C) (hi : i ≤ 4*k) (hp : 1 ≤ i) :
    (2:ℝ)^i * bump P Q (2^i) ≤ 4*d P Q := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  have h₁ := low P Q (2^i) (2^i)
  rw [← Nat.mul_two,← pow_succ,Nat.cast_pow,Nat.cast_ofNat] at h₁
  have h₂ := (control_both h hk hc (i:=i) (by omega)).2
  unfold g at h₂
  rw [pow_succ]
  linarith only [h₁,h₂]

lemma more_bound (h : IndControl P Q C (2^(6*k))) (hk : 10 ≤ k)
    (hc : (2:ℝ)^k ≤ C) :
    (2:ℝ)^k * ((Z P Q (2^(4*k)+2^(3*k))).H - (Z P Q (2^(4*k))).H) ≤
      4*d P Q := by
  have h₁ := high P Q (2^(4*k)) (2^(3*k))
  rw [Nat.cast_pow,Nat.cast_ofNat] at h₁
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ 2^k)).trans ?_
  rw [← mul_assoc,← pow_add,show k + 3*k = 4*k by omega]
  exact bump_bound h hk hc le_rfl (by omega)

end Projections.Dilate.Had
