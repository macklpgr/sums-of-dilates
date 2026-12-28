import Projections.DilateSetsUniform

/-! # Counting an image by observing two ordinary sums and a swapped target -/
noncomputable section
namespace Projections.Dilate
open ExactShin Real Finset Projections.Dilate.Dist
open scoped Classical
variable {G : Type} [AddCommGroup G]

lemma representative (a b : ℤ) (A B : Finset G) :
    ∃ p : G → G × G, ∀ z ∈ dilates a b A B,
      (p z).1 ∈ A ∧ (p z).2 ∈ B ∧ a • (p z).1 + b • (p z).2 = z := by
  have h (z : G) : ∃ w : G × G, z ∈ dilates a b A B →
      w.1 ∈ A ∧ w.2 ∈ B ∧ a • w.1 + b • w.2 = z := by
    by_cases hz : z ∈ dilates a b A B
    · obtain ⟨w,hw,he⟩ := mem_image.mp hz
      exact ⟨w,fun _ => ⟨(mem_product.mp hw).1,(mem_product.mp hw).2,he⟩⟩
    exact ⟨0,fun hh => (hz hh).elim⟩
  exact Classical.skolem.mp h

theorem triple_count (a b : ℤ) {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    log (dilates a b A B).card + (log A.card + log B.card) ≤
      (((Dist.uniform A hA).sc b).cv ((Dist.uniform B hB).sc a)).H +
      2 * log (dilates 1 1 A B).card := by
  let P := Dist.uniform A hA
  let Q := Dist.uniform B hB
  let W := Dist.uniform (dilates a b A B) (dilates_nonempty hA hB _ _)
  let V := W.prod (P.prod Q)
  obtain ⟨p,hp⟩ := representative a b A B
  let f (i : G × G × G) := (p i.1).1 + i.2.2
  let g (i : G × G × G) := i.2.1 + (p i.1).2
  let t (i : G × G × G) := b • i.2.1 + a • i.2.2
  have hs (i) (hi : i ∈ V.raw.supp) :
      i.1 ∈ dilates a b A B ∧ i.2.1 ∈ A ∧ i.2.2 ∈ B := by
    obtain ⟨h₁,h₂⟩ := mem_prod.mp hi
    exact ⟨h₁,mem_prod.mp h₂⟩
  have hf : ent V.raw f ≤ log (dilates 1 1 A B).card := by
    refine ent_bound _ _ _ _ (fun i hi => ?_) le_rfl
    exact mem_sums (hp _ (hs i hi).1).1 (hs i hi).2.2
  have hg : ent V.raw g ≤ log (dilates 1 1 A B).card := by
    refine ent_bound _ _ _ _ (fun i hi => ?_) le_rfl
    exact mem_sums (hs i hi).2.1 (hp _ (hs i hi).1).2.1
  have ht : V.map t = (P.sc b).cv (Q.sc a) := by
    apply Dist.ext
    intro φ
    simp only [V,t,ev_map,ev_prod,ev_const,ev_cv,ev_sc]
  have hv : V.H = log (dilates a b A B).card + (log A.card+log B.card) := by
    unfold V W P Q
    rw [H_prod,H_prod,H_uniform,H_uniform,H_uniform]
  have hx (i) (hi : i ∈ V.raw.supp) : a • f i + b • g i - t i = i.1 := by
    have he := (hp _ (hs i hi).1).2.2
    unfold f g t
    rw [smul_add,smul_add]
    exact Eq.trans (by abel) he
  have hh : Factors V.raw id (Cross.pair t (Cross.pair f g)) := by
    intro i hi j hj h
    obtain ⟨h₁,h₂,h₃⟩ : t i = t j ∧ f i = f j ∧ g i = g j := by
      simpa only [Cross.pair,Prod.mk.injEq] using h
    have he : i.1 = j.1 := by rw [← hx i hi,h₁,h₂,h₃,hx j hj]
    unfold f at h₂
    unfold g at h₃
    rw [he] at h₂ h₃
    exact Prod.ext he (Prod.ext (add_right_cancel h₃) (add_left_cancel h₂))
  rw [← hv,← show V.map t = _ from ht,H_map]
  have h₀ : V.H ≤ ent V.raw (Cross.pair t (Cross.pair f g)) := ent_le_of_factor hh
  linarith only [h₀,Cross.subadd V.raw t (Cross.pair f g),Cross.subadd V.raw f g,hf,hg]

end Projections.Dilate
