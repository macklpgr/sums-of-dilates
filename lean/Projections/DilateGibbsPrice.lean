import Projections.DilateGibbsLaw

/-! # Entropy costs from the Gibbs variational inequality -/

noncomputable section
open Finset Real
namespace Projections.Dilate.Gibbs
open Projections.Dilate.Dist ExactShin
open scoped Classical

variable {α G : Type} [AddCommGroup G]


lemma variational [Fintype α] (Q : Dist α) {f : α → ℝ} (hn : ∀ x, 0 ≤ f x)
    (hp : ∀ x ∈ Q.raw.supp, 0 < f x) (h : 0 < ∑ x, f x) :
    Q.H ≤ log (∑ x, f x) + Q.ev (fun x => -log (f x)) := by
  have ht : ∑ a ∈ Q.raw.supp.image id, f a / ∑ x, f x ≤ 1 := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
      div_nonneg (hn x) h.le)
    simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ h.ne', le_refl]
  refine (gibbs Q.raw id _ (fun x => div_nonneg (hn x) h.le)
    (fun x hx _ => div_pos (hp x hx) h) ht).trans_eq ?_
  rw [← Q.ev_const (log _), ← Q.raw.avg_add]
  apply Q.ev_congr
  intro x hx
  simp only [id_eq,log_div (hp x hx).ne' h.ne']
  ring

variable [Fintype G] {f : G → ℝ}

lemma cross (h : Admissible f) (Q : Dist G) (hp : ∀ x ∈ Q.raw.supp, 0 < f x) :
    Q.H ≤ log (mass f) + Q.ev (potential f) :=
  variational Q h.nonneg hp (mass_pos h)

lemma tri_pos (h : Admissible f) {z : G × G} (hz : z ∈ (pair h).raw.supp) :
    0 < f z.1 ∧ 0 < f z.2 ∧ 0 < f (-z.1-z.2) := by
  have ht : 0 < tri f z := (mem_filter.mp hz).2
  refine ⟨lt_of_le_of_ne (h.nonneg _) ?_,lt_of_le_of_ne (h.nonneg _) ?_,
    lt_of_le_of_ne (h.nonneg _) ?_⟩ <;>
    intro he <;> simp [tri,← he] at ht

lemma on_marginal (h : Admissible f) : ∀ y ∈ (marginal h).raw.supp, 0 < f y := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
  exact (tri_pos h hz).1

lemma on_cond (h : Admissible f) {y : G} (hy : y ∈ (marginal h).raw.supp) :
    ∀ x ∈ ((pair h).given y).raw.supp, 0 < f x := by
  intro x hx
  have he := mul_pos ((marginal h).pos y hy) (((pair h).given y).pos x hx)
  unfold marginal at he
  rw [given_weight] at he
  exact (tri_pos h (show (y,x) ∈ (pair h).raw.supp from
    by_contra fun hn => he.ne' ((pair h).raw.outside _ hn))).2.1

lemma out_H (h : Admissible f) : (pair h).out.H = (marginal h).H := by
  have he : (pair h).out.map Neg.neg = marginal h := by
    rw [out,Dist.map_map,← third h]
    congr 1
    funext z
    abel
  rw [←he,H_inj _ neg_injective]

lemma H_eq (h : Admissible f) :
    (pair h).H = log (partition f) + 6*(marginal h).ev (potential f) := by
  have hs := congrArg (fun Q : Dist G => Q.ev (potential f)) (snd h)
  have ht := congrArg (fun Q : Dist G => Q.ev (potential f)) (third h)
  rw [ev_map] at hs ht
  have he : (pair h).H = (pair h).ev (fun z => log (partition f) +
      2*(potential f z.1 + potential f z.2 + potential f (-z.1-z.2))) := by
    rw [H_ev]
    apply ev_congr
    intro z hz
    obtain ⟨h₁,h₂,h₃⟩ := tri_pos h hz
    have hp : 0 < tri f z := (mem_filter.mp hz).2
    change -log (tri f z / partition f) = _
    rw [log_div hp.ne' (part_pos h).ne',tri,log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
    unfold potential
    norm_num
    ring
  rw [he,ev,FinProb.avg_add,FinProb.avg_const,FinProb.avg_mul,FinProb.avg_add,FinProb.avg_add]
  have h₁ : (pair h).ev (fun z => potential f z.1) = (marginal h).ev (potential f) :=
    ((pair h).ev_map Prod.fst (potential f)).symm
  unfold ev at h₁ hs ht
  rw [h₁,hs,ht]
  ring

end Projections.Dilate.Gibbs
