import Projections.DilateIndLowerShell

/-! # An entropy bound for a finite integer law in terms of its second moment -/
noncomputable section
namespace Projections.Dilate.IndLower
open ExactShin Real Finset Projections.Dilate.Dist
open scoped Classical

def second (P : Dist ℤ) := P.ev (fun x => (x:ℝ)^2)

lemma shell_le (B : ℕ) (x : ℤ) : (B:ℝ)^2 * shell B x ≤ (x:ℝ)^2 := by
  have h : B^2 * shell B x ≤ x.natAbs^2 := by
    calc
      _ ≤ B^2*(shell B x)^2 := by
        apply Nat.mul_le_mul_left
        nlinarith [Nat.zero_le (shell B x)]
      _ = (shell B x * B)^2 := by rw [mul_pow,mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) _
  have h' : (B:ℝ)^2 * shell B x ≤ (x.natAbs:ℝ)^2 := by exact_mod_cast h
  simpa only [Nat.cast_natAbs,Int.cast_abs,sq_abs] using h'

lemma avg_shell (P : Dist ℤ) {B : ℕ} (hB : 0 < B) (h : second P ≤ (B:ℝ)^2) :
    P.ev (fun x => (shell B x:ℝ)) ≤ 1 := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (B:ℝ)^2 by positivity)
  rw [mul_one]
  apply le_trans _ h
  rw [Dist.ev,← FinProb.avg_mul]
  exact P.raw.avg_mono fun x _ _ => shell_le B x

lemma H_bound (P : Dist ℤ) {B : ℕ} (hB : 0 < B) (h : second P ≤ (B:ℝ)^2) :
    P.H ≤ log B + 3*log 2 := by
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  have hp (x : ℤ) : 0 < weight B x := by unfold weight; positivity
  have hg : P.H ≤ P.ev (fun x => -log (weight B x)) :=
    gibbs P.raw id (weight B) (fun x => (hp x).le) (fun x _ _ => hp x)
      (mass _ hB)
  have he (x : ℤ) : -log (weight B x) = log B + 2*log 2 + log 2 * shell B x := by
    rw [weight, log_div (by positivity) (by positivity),log_pow,log_inv,
      log_mul (by positivity) hb.ne',show (4:ℝ) = 2^2 by norm_num,log_pow]
    push_cast
    ring
  simp only [he,Dist.ev,FinProb.avg_add,FinProb.avg_mul,FinProb.avg_const] at hg
  have ht := mul_le_mul_of_nonneg_left (avg_shell P hB h) (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
  linarith only [hg,ht]

end Projections.Dilate.IndLower
