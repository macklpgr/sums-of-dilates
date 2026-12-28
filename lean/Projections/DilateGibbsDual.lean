import Projections.DilateGibbsCollision

/-! # A Fourier dual law of controlled entropy, potential and doubling -/

noncomputable section
open Finset Real
namespace Projections.Dilate.Gibbs
open Projections.Dilate.Dist ExactShin
open scoped Classical

variable {α G : Type} [AddCommGroup G]


namespace Pairing
variable {T : Type} [AddCommGroup T] (B : Pairing G T)

variable [Fintype G] [Fintype T]

lemma partition_bound (P : Dist G) :
    2*(log (Fintype.card T)-P.H)-6*d P P ≤ log (partition (B.spec P)) := by
  have hc : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [B.partition_eq,log_mul (by positivity) (collision_pos _).ne',log_pow]
  norm_num
  linarith only [collision_bound (shared (P.cv P)),shared_bound P]

omit [Fintype G] in
lemma log_mass (P : Dist G) :
    log (mass (B.spec P)) = log (Fintype.card T) + log (collision P) := by
  rw [B.parseval,log_mul (by exact_mod_cast (Fintype.card_ne_zero (α := T))) (collision_pos _).ne']

theorem dual (P : Dist G) :
    ∃ Q : Dist T, (∀ x ∈ Q.raw.supp, 0 < B.spec P x) ∧
    d Q Q ≤ 24*d P P + 8*(P.H + log (collision P)) ∧
    Q.ev (potential (B.spec P)) ≤ 24*d P P + 8*(P.H + log (collision P)) ∧
    log (Fintype.card T)-P.H-Q.H ≤ 24*d P P + 8*(P.H + log (collision P)) ∧
    Q.H+P.H-log (Fintype.card T) ≤ 24*d P P + 9*(P.H + log (collision P)) := by
  have h : 2*log (mass (B.spec P))-(6*d P P+2*(P.H+log (collision P))) ≤
      log (partition (B.spec P)) := by
    rw [B.log_mass]
    linarith only [B.partition_bound P]
  obtain ⟨Q,hp,hd,hv,hh⟩ := select (B.admissible P) h
  rw [B.log_mass,abs_le] at hh
  refine ⟨Q,hp,?_,?_,?_,?_⟩ <;> linarith only [hd,hv,hh.1,hh.2,collision_bound P]

theorem dual_uniform (A : Finset G) (hA : A.Nonempty) :
    let P := Dist.uniform A hA
    ∃ Q : Dist T, (∀ x ∈ Q.raw.supp, 0 < B.spec P x) ∧ d Q Q ≤ 24*d P P ∧
      Q.ev (potential (B.spec P)) ≤ 24*d P P ∧
      |Q.H+P.H-log (Fintype.card T)| ≤ 24*d P P := by
  obtain ⟨Q,hp,hd,hv,hl,hu⟩ := B.dual (Dist.uniform A hA)
  dsimp only
  refine ⟨Q,hp,?_,?_,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith only [hd,hv,hl,hu,log_collision_uniform A hA]

end Pairing

end Projections.Dilate.Gibbs
