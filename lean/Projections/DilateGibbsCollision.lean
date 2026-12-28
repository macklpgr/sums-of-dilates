import Projections.DilateGibbsParseval
import Projections.DilateSetsUniform

/-! # The collision lower bound for two sums sharing a common input -/

noncomputable section
open Finset Real
namespace Projections.Dilate.Gibbs
open Projections.Dilate.Dist ExactShin
open scoped Classical

variable {α G : Type} [AddCommGroup G]


lemma collision_bound [Fintype α] (P : Dist α) : -P.H ≤ log (collision P) := by
  have hs : (∑ x, (P.raw.w x)^2) = collision P := by
    symm
    apply sum_subset (subset_univ _)
    intro x _ hx
    rw [P.raw.outside x hx]
    simp
  have hv := variational P (fun x => sq_nonneg (P.raw.w x))
    (fun x hx => pow_pos (P.pos x hx) 2) (hs.symm ▸ collision_pos P)
  have he : P.ev (fun x => -log (P.raw.w x ^ 2)) = 2*P.H := by
    rw [H_ev,←P.raw.avg_mul]
    apply ev_congr
    intro x _
    rw [log_pow]
    norm_num
  rw [he,hs] at hv
  linarith

lemma log_collision_uniform (A : Finset α) (hA : A.Nonempty) :
    log (collision (Dist.uniform A hA)) = -(Dist.uniform A hA).H := by
  have hp : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hA
  have he : collision (Dist.uniform A hA) = (A.card : ℝ)⁻¹ := by
    change ∑ x ∈ A, (if x ∈ A then (A.card : ℝ)⁻¹ else 0)^2 = _
    rw [sum_congr rfl (g := fun _ => ((A.card : ℝ)⁻¹)^2) fun x hx => by rw [if_pos hx]]
    rw [sum_const,nsmul_eq_mul,sq,←mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  rw [he,log_inv,H_uniform]

def shared (R : Dist G) : Dist (G × G) :=
  ((R.prod R).prod R).map fun z => (z.1.1+z.2,z.1.2+z.2)

lemma shared_ent (R : Dist G) : (shared R).H ≤ 2*(R.cv R).H := by
  have hf : (shared R).map Prod.fst = R.cv R := by
    ext g
    simp only [shared,ev_map,ev_prod,ev_const,ev_cv]
  have hs : (shared R).map Prod.snd = R.cv R := by
    ext g
    simp only [shared,ev_map,ev_prod,ev_const,ev_cv]
  simpa [hf,hs,two_mul] using H_pair (shared R)

lemma shared_bound (P : Dist G) : (shared (P.cv P)).H ≤ 2*P.H+6*d P P := by
  have h := shared_ent (P.cv P)
  have h₁ := P.H_cv_mono P P
  have h₂ := (P.cv P).H_cv_mono P P
  rw [cv_assoc (P.cv P) P P] at h₂
  unfold d M
  linarith

namespace Pairing
variable {T : Type} [AddCommGroup T] (B : Pairing G T)

lemma phi_shared (R : Dist G) (t : T × T) :
    B.square.phi (shared R) t = B.phi R t.1 * B.phi R t.2 * B.phi R (t.1+t.2) := by
  have he (a : (G × G) × G) :
      B.square.χ t (a.1.1+a.2,a.1.2+a.2) =
      B.χ t.1 a.1.1 * B.χ t.2 a.1.2 * B.χ (t.1+t.2) a.2 := by
    simp only [square,B.add,B.add']
    ring
  unfold phi shared
  rw [ceval_map]
  simp only [he,ceval_prod,ceval_mul,ceval_mul']

lemma spec_shared (P : Dist G) (t : T × T) :
    B.square.spec (shared (P.cv P)) t = tri (B.spec P) t := by
  rw [spec,B.phi_shared,Complex.normSq_mul,Complex.normSq_mul,tri,
    show -t.1-t.2 = -(t.1+t.2) by abel,B.spec_neg]
  simp only [spec,B.phi_cv,Complex.normSq_mul,sq]

variable [Fintype T]

theorem partition_eq (P : Dist G) :
    partition (B.spec P) = (Fintype.card T : ℝ)^2 * collision (shared (P.cv P)) := by
  rw [partition,←funext (B.spec_shared P)]
  rw [←mass,B.square.parseval,Fintype.card_prod,Nat.cast_mul,sq]

end Pairing

end Projections.Dilate.Gibbs
