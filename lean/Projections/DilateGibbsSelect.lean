import Projections.DilateGibbsPrice

/-! # Selecting a near-flat component with small doubling -/

noncomputable section
open Finset Real
namespace Projections.Dilate.Gibbs
open Projections.Dilate.Dist ExactShin
open scoped Classical

variable {α G : Type} [AddCommGroup G]


lemma ev_min (P : Dist α) (t : α → ℝ) : ∃ x ∈ P.raw.supp, t x ≤ P.ev t := by
  have hn : P.raw.supp.Nonempty := by simpa using P.raw.image_nonempty id
  obtain ⟨x,hx,he⟩ := exists_min_image P.raw.supp t hn
  exact ⟨x,hx, (P.ev_const (t x)).symm.le.trans (P.ev_mono he)⟩

variable {f : G → ℝ}

lemma ev_nonneg (h : Admissible f) (P : Dist G) : 0 ≤ P.ev (potential f) :=
  (P.ev_const 0).symm.le.trans (P.ev_mono fun x _ =>
    neg_nonneg.mpr (log_nonpos (h.nonneg x) (h.le x)))

variable [Fintype G]

lemma diff_sum (h : Admissible f) {y : G} (hy : y ∈ (marginal h).raw.supp) :
    (diff ((pair h).given y)).H = (((pair h).given y).cv ((pair h).given y)).H := by
  let P := (pair h).given y
  have hi : Function.Injective (fun x : G => x-y) := fun _ _ e => sub_left_inj.mp e
  have he : (diff P).map (fun x => x-y) = P.cv (P.map (reflect y)) := by
    ext t
    simp only [diff,cv,ev_map,ev_prod]
    apply P.ev_congr
    intro x _
    apply P.ev_congr
    intro z _
    congr 1
    unfold reflect
    abel
  have ht : P.map (reflect y) = P := reflect_cond h hy
  rw [ht] at he
  exact ((diff P).H_inj hi).symm.trans (congrArg H he)

lemma mean_d (h : Admissible f) :
    (marginal h).ev (fun y => d ((pair h).given y) ((pair h).given y)) ≤
    3 * (2*(marginal h).H-(pair h).H) := by
  have he := conditional_difference (pair h)
  rw [snd h,out_H h] at he
  have hc := H_given (pair h)
  let Q := (pair h).given
  have hs : (marginal h).ev (fun y => d (Q y) (Q y)) =
      (marginal h).ev (fun y => (diff (Q y)).H - (Q y).H) := by
    apply ev_congr
    intro y hy
    unfold Q d M
    rw [diff_sum h hy]
    ring
  rw [hs,ev,(marginal h).raw.avg_sub]
  unfold marginal Q
  unfold ev at hc he
  unfold marginal at he
  rw [hc]
  linarith

def score (f : G → ℝ) (P : Dist G) :=
  d P P + 2*P.ev (potential f) + log (mass f) - P.H

lemma mean_score (h : Admissible f) {D : ℝ}
    (hD : 2*log (mass f)-D ≤ log (partition f)) :
    (marginal h).ev (fun y => score f ((pair h).given y)) ≤ 4*D := by
  have he : (marginal h).ev (fun y => ((pair h).given y).ev (potential f)) =
      (marginal h).ev (potential f) := by
    rw [←ev_bind]
    unfold marginal
    rw [bind_given,snd h]
    rfl
  have hs : (marginal h).ev (fun y => ((pair h).given y).H) =
      (pair h).H - (marginal h).H := H_given (pair h)
  unfold score
  unfold ev at he hs ⊢
  rw [(marginal h).raw.avg_sub,(marginal h).raw.avg_add,(marginal h).raw.avg_const,
    (marginal h).raw.avg_add,(marginal h).raw.avg_mul,he,hs]
  linarith only [mean_d h,cross h (marginal h) (on_marginal h),H_eq h,hD,
    ev_nonneg h (marginal h)]

theorem select (h : Admissible f) {D : ℝ}
    (hD : 2*log (mass f)-D ≤ log (partition f)) :
    ∃ Q : Dist G, (∀ x ∈ Q.raw.supp, 0 < f x) ∧
    d Q Q ≤ 4*D ∧ Q.ev (potential f) ≤ 4*D ∧ |Q.H-log (mass f)| ≤ 4*D := by
  obtain ⟨y,hy,hm⟩ := ev_min (marginal h) fun y => score f ((pair h).given y)
  have hs := hm.trans (mean_score h hD)
  let Q := (pair h).given y
  have hp : ∀ x ∈ Q.raw.supp, 0 < f x := on_cond h hy
  have h₁ := cross h Q hp
  have h₂ := d_nonneg Q Q
  have h₃ := ev_nonneg h Q
  change score f Q ≤ _ at hs
  unfold score at hs
  refine ⟨Q,hp,?_,?_,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith

end Projections.Dilate.Gibbs
