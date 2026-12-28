import Projections.ExactShinCertificate

/-
Adapted from C3bRecord at commit f1fde600a40895638dd1fa5d4051adcf8f8f33b1
https://github.com/Dimweaker/c3b-katz-tao-5435582-2985125

MIT License

Copyright (c) 2026 C3bRecord contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


/-! Random selector reduction. Rather than summing over the product of all the
conditional laws we derandomise, one difference at a time. The supporting linear
functional (cross entropy at the original marginals) majorises entropy by Gibbs.
Its minimum on a fibre is at most the cost of every sample from that fibre. -/
noncomputable section
namespace Projections.ExactShin
open Finset Real
open scoped Classical
universe u
variable {Ω G : Type u} [AddCommGroup G]

private def cost (P : FinProb Ω) (f : Ω → G) (x : G) := -log (P.push f x)

omit [AddCommGroup G] in
private lemma selected_cost (P : FinProb Ω) (f : Ω → G) (r : Ω → Ω)
    (hr : ∀ i ∈ P.supp, 0 < P.w i → r i ∈ P.supp ∧ 0 < P.w (r i)) :
    ent P (fun i => f (r i)) ≤ P.avg (fun i => cost P f (f (r i))) := by
  apply gibbs P _ (P.push f) (P.push_nonneg _)
  · intro i hi hp
    exact P.push_pos f _ (hr i hi hp).1 (hr i hi hp).2
  · have hzero (a : G) (ha : a ∉ P.supp.image f) : P.push f a = 0 := by
      apply sum_eq_zero
      intro x hx
      exact False.elim (ha (mem_image.mpr ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩))
    rw [← P.push_total f]
    let A := P.supp.image fun i => f (r i)
    calc
      _ ≤ ∑ a ∈ A ∪ P.supp.image f, P.push f a :=
        sum_le_sum_of_subset_of_nonneg subset_union_left (fun i _ _ => P.push_nonneg _ _)
      _ = _ := (sum_subset subset_union_right fun i _ hi => hzero i hi).symm

lemma select_difference (P : FinProb Ω) (X Y : Ω → G) :
    ∃ U V : Ω → G, DiffInj P U V ∧
      ent P (fun i => (U i,V i)) = ent P (fun i => X i - Y i) ∧
      2907355609356 * ent P U + 2907355609356 * ent P V + 1896556332485 * ent P (fun i => U i + V i) ≤
      2907355609356 * ent P X + 2907355609356 * ent P Y + 1896556332485 * ent P (fun i => X i + Y i) := by
  let D i := X i - Y i
  let S i := X i + Y i
  let C i := 2907355609356 * cost P X (X i) + 2907355609356 * cost P Y (Y i) + 1896556332485 * cost P S (S i)
  let B (d : G) := P.supp.filter fun i => D i = d
  let A (d : G) := (B d).filter fun i => 0 < P.w i
  have ex (d : G) : ∃ i : Ω, (B d).Nonempty → i ∈ B d ∧
      ∀ j ∈ B d, 0 < P.w j → 0 < P.w i ∧ C i ≤ C j := by
    by_cases a : (A d).Nonempty
    · obtain ⟨i,h,m⟩ := exists_min_image (A d) C a
      exact ⟨i,fun _ => ⟨(mem_filter.mp h).1,fun j hj p =>
        ⟨(mem_filter.mp h).2,m j (mem_filter.mpr ⟨hj,p⟩)⟩⟩⟩
    by_cases b : (B d).Nonempty
    · obtain ⟨i,h⟩ := b
      exact ⟨i,fun _ => ⟨h,fun j hj p => False.elim (a ⟨j,mem_filter.mpr ⟨hj,p⟩⟩)⟩⟩
    obtain ⟨i,_⟩ := P.image_nonempty id
    exact ⟨i,fun h => False.elim (b h)⟩
  choose pick h using ex
  let r i := pick (D i)
  have mem (i) (hi : i ∈ P.supp) : i ∈ B (D i) := mem_filter.mpr ⟨hi,rfl⟩
  have spec (i) (hi : i ∈ P.supp) := h (D i) ⟨i,mem i hi⟩
  have hd (i) (hi : i ∈ P.supp) : D (r i) = D i := (mem_filter.mp (spec i hi).1).2
  have hr (i) (hi : i ∈ P.supp) (hp : 0 < P.w i) : r i ∈ P.supp ∧ 0 < P.w (r i) :=
    ⟨(mem_filter.mp (spec i hi).1).1,((spec i hi).2 i (mem i hi) hp).1⟩
  refine ⟨fun i => X (r i),fun i => Y (r i),?_,?_,?_⟩
  · intro i hi j hj e
    change D (r i) = D (r j) at e
    rw [hd i hi,hd j hj] at e
    simp [r,e]
  · apply ent_eq_of_equiv
    intro i hi j hj
    change (X (r i),Y (r i)) = (X (r j),Y (r j)) ↔ D i = D j
    constructor
    · intro e
      rw [← hd i hi,← hd j hj]
      exact congrArg (fun p : G × G => p.1 - p.2) e
    intro e; simp [r,e]
  · have ec : P.avg (fun i => C (r i)) ≤ P.avg C :=
      P.avg_mono fun i hi hp => ((spec i hi).2 i (mem i hi) hp).2
    unfold C at ec
    simp only [FinProb.avg_add,FinProb.avg_mul] at ec
    change 2907355609356 * ent P (fun i => X (r i)) + 2907355609356 * ent P (fun i => Y (r i)) +
        1896556332485 * ent P (fun i => S (r i)) ≤
        2907355609356 * ent P X + 2907355609356 * ent P Y + 1896556332485 * ent P S
    have ex' (f : Ω → G) : P.avg (fun i => cost P f (f i)) = ent P f := (ent_avg P f).symm
    rw [ex' X,ex' Y,ex' S] at ec
    exact le_trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (selected_cost P X r hr) (by norm_num))
      (mul_le_mul_of_nonneg_left (selected_cost P Y r hr) (by norm_num)))
      (mul_le_mul_of_nonneg_left (selected_cost P S r hr) (by norm_num))) ec

/-- Uniform sampling of the difference set. -/
def uniform (s : Finset Ω) (h : s.Nonempty) : FinProb Ω where
  supp := s
  w x := if x ∈ s then (s.card : ℝ)⁻¹ else 0
  nonneg := by intro x; split <;> positivity
  total := by
    have e : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
    rw [sum_congr rfl (g := fun _ : Ω => (s.card : ℝ)⁻¹) (fun i hi => by simp [hi])]
    simp [e]
  outside := by intro i hi; simp [hi]

lemma uniform_id (s : Finset Ω) (h : s.Nonempty) : ent (uniform s h) id = log s.card := by
  have he := ent_eq_log_card_uniform (uniform s h) id
  simp only [uniform,image_id] at he
  apply he
  intro x hx
  have hs : s.filter (fun y => y = x) = {x} := by ext i; simp; grind
  simp [FinProb.push,hs,hx]

omit [AddCommGroup G] in
lemma ent_bound (P : FinProb Ω) (f : Ω → G) (s : Finset G) (m : ℕ)
    (hf : ∀ x ∈ P.supp, f x ∈ s) (hs : s.card ≤ m) : ent P f ≤ log m := by
  apply (ent_le_log_card P f).trans
  apply log_le_log
  · exact_mod_cast card_pos.mpr (P.image_nonempty f)
  exact_mod_cast le_trans (card_le_card (image_subset_iff.mpr hf)) hs

end Projections.ExactShin
