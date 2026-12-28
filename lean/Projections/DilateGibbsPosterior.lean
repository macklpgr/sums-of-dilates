import Projections.DilateGibbsShift

/-! # Cost of conditioning a latent variable on a translated observation -/

noncomputable section
open Finset Real
namespace Projections.Dilate.Gibbs
open Projections.Dilate.Dist ExactShin
open scoped Classical

variable {α G : Type} [AddCommGroup G]

variable {L : Type} (D : L → G) (Q : Dist G) (R : Dist L)

def posterior := (R.prod Q).map (fun z => (D z.1 + z.2,z.1))

lemma posterior_fst : (posterior D Q R).map Prod.fst = (R.map D).cv Q := by
  ext t
  simp only [posterior,ev_cv,ev_prod,ev_map]

lemma posterior_H : (posterior D Q R).H = R.H + Q.H := by
  have hi : Function.Injective (fun z : L × G => (D z.1 + z.2,z.1)) := by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨he,rfl⟩ := h
    exact Prod.ext rfl (add_left_cancel he)
  rw [posterior,H_inj _ hi,H_prod]

lemma posterior_ev (f : G → ℝ) (g : L → ℝ) :
    (posterior D Q R).ev (fun z => f (z.1-D z.2)+g z.2) = Q.ev f + R.ev g := by
  simp only [posterior,ev_map,ev_prod,add_sub_cancel_left]
  unfold ev
  rw [←R.raw.avg_const (Q.raw.avg f),←R.raw.avg_add]
  apply R.ev_congr
  intro x _
  rw [Q.raw.avg_add,Q.raw.avg_const]

lemma posterior_mem {c : G} {t : L} (hc : c ∈ ((posterior D Q R).map Prod.fst).raw.supp)
    (ht : t ∈ ((posterior D Q R).given c).raw.supp) :
    c-D t ∈ Q.raw.supp ∧ t ∈ R.raw.supp := by
  have he := mul_pos (((posterior D Q R).map Prod.fst).pos c hc)
    (((posterior D Q R).given c).pos t ht)
  rw [given_weight] at he
  have hm : (c,t) ∈ (posterior D Q R).raw.supp :=
    by_contra fun hn => he.ne' ((posterior D Q R).raw.outside _ hn)
  obtain ⟨⟨u,v⟩,hu,he⟩ := mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  rw [add_sub_cancel_left]
  exact ⟨(mem_prod.mp hu).2,(mem_prod.mp hu).1⟩

lemma posterior_H_bound (f : G → ℝ) (g : L → ℝ) (C : ℝ)
    (h : ∀ c ∈ ((posterior D Q R).map Prod.fst).raw.supp,
      ((posterior D Q R).given c).H ≤ C +
      ((posterior D Q R).given c).ev (fun t => f (c-D t)+g t)) :
    R.H + Q.H - ((R.map D).cv Q).H ≤ C + (Q.ev f + R.ev g) := by
  have he := ((posterior D Q R).map Prod.fst).ev_mono h
  rw [H_given,posterior_H,ev,((posterior D Q R).map Prod.fst).raw.avg_add,
    ((posterior D Q R).map Prod.fst).raw.avg_const,
    posterior_fst] at he
  rw [←posterior_ev D Q R f g,←ev_given,posterior_fst]
  exact he

end Projections.Dilate.Gibbs
