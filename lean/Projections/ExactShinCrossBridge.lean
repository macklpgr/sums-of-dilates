import Projections.ExactShinCross

/-! # Two conditional copies and their shared sum -/

namespace Projections.ExactShin.Cross

noncomputable section
universe u
variable {Ω G : Type u} [AddCommGroup G]

def four (a b c d : Ω → G) := pair a (pair b (pair c d))

set_option maxHeartbeats 800000 in
lemma bridge (P : FinProb Ω) (a b c d : Ω → G) :
    2 * (2 * ent P (four a b c d) -
      (ent P (a+b) + ent P c + ent P d)) ≤
      ent P a + ent P b + ent P c + ent P d + ent P a + ent P b +
      ent P (a+c) + ent P (d+b) +
      ent P (pair d b) + ent P (pair a c) - ent P (d-b) - ent P (a-c) := by
  let W := pair (a+b) (pair c d)
  let F := four a b c d
  have hw : Factors P W F := by
    intro i _ j _ h
    simp only [F,four,pair,Prod.mk.injEq] at h
    simp only [W,pair,Pi.add_apply,h.1,h.2.1,h.2.2.1,h.2.2.2]
  obtain ⟨R,h⟩ := exists_cond_copy P W
  have e (i) (hi : i ∈ R.supp) :
      a i.2 + b i.2 = a i.1 + b i.1 ∧ c i.2 = c i.1 ∧ d i.2 = d i.1 := by
    simpa only [W,pair,Prod.mk.injEq,Pi.add_apply] using (h.mem _ hi).2.2
  have ht := twoSides R (a ∘ Prod.fst) (b ∘ Prod.fst) (c ∘ Prod.fst) (d ∘ Prod.fst)
    (a ∘ Prod.snd) (b ∘ Prod.snd) (fun i hi => (e i hi).1.symm)
  have hs : ent R (book (a ∘ Prod.fst) (b ∘ Prod.fst) (c ∘ Prod.fst) (d ∘ Prod.fst)
      (a ∘ Prod.snd) (b ∘ Prod.snd)) = ent R (fun i => (F i.1,F i.2)) := by
    apply ent_eq_of_equiv
    intro i hi j hj
    simp only [book,F,four,pair,Prod.mk.injEq,Function.comp_apply,(e i hi).2.1,
      (e i hi).2.2,(e j hj).2.1,(e j hj).2.2]
    tauto
  have hs₁ : ent R ((a ∘ Prod.snd) + (c ∘ Prod.fst)) = ent P (a+c) := by
    refine (congr R (b := fun i => (a+c) i.2) ?_).trans (h.entR _)
    intro i hi
    simp only [Pi.add_apply,Function.comp_apply,(e i hi).2.1]
  have hs₂ : ent R ((d ∘ Prod.fst) + (b ∘ Prod.snd)) = ent P (d+b) := by
    refine (congr R (b := fun i => (d+b) i.2) ?_).trans (h.entR _)
    intro i hi
    simp only [Pi.add_apply,Function.comp_apply,(e i hi).2.2]
  rw [hs,hs₁,hs₂] at ht
  change 2 * ent R (fun i => (F i.1,F i.2)) ≤
    ent R (fun i => a i.1) + ent R (fun i => b i.1) + ent R (fun i => c i.1) +
    ent R (fun i => d i.1) + ent R (fun i => a i.2) + ent R (fun i => b i.2) +
    ent P (a+c) + ent P (d+b) + ent R (fun i => pair d b i.1) +
    ent R (fun i => pair a c i.1) - ent R (fun i => (d-b) i.1) -
    ent R (fun i => (a-c) i.1) at ht
  rw [h.entL a,h.entL b,h.entL c,h.entL d,h.entR a,h.entR b,
    h.entL (pair d b),h.entL (pair a c),h.entL (d-b),h.entL (a-c)] at ht
  have hci := h.ci hw hw
  have hi := subadd P (a+b) (pair c d)
  change ent P W ≤ _ at hi
  have hj := subadd P c d
  change 2 * (2 * ent P F - _) ≤ _
  linarith

def three (a b c : Ω → G) := pair a (pair b c)

lemma second (P : FinProb Ω) (a b c : Ω → G) :
    2 * (2 * (ent P (three a b c) + ent P (pair a b) - ent P b) -
      (ent P (a+b) + ent P c + ent P a)) ≤
      ent P a + ent P b + ent P c + ent P a + ent P a + ent P b +
      ent P (a+c) + ent P (a+b) +
      ent P (pair a b) + ent P (pair a c) - ent P (a-b) - ent P (a-c) := by
  obtain ⟨R,h⟩ := exists_cond_copy P b
  have e (i) (hi : i ∈ R.supp) : b i.2 = b i.1 := (h.mem i hi).2.2
  have ht := bridge R (a ∘ Prod.fst) (b ∘ Prod.fst) (c ∘ Prod.fst) (a ∘ Prod.snd)
  have hs : ent R (four (a ∘ Prod.fst) (b ∘ Prod.fst) (c ∘ Prod.fst) (a ∘ Prod.snd)) =
      ent P (three a b c) + ent P (pair a b) - ent P b := by
    have hci := h.ci (f := three a b c) (g := pair a b)
      (fun _ _ _ _ he => (Prod.mk.inj (Prod.mk.inj he).2).1)
      (fun _ _ _ _ he => (Prod.mk.inj he).2)
    rw [sub_eq_zero] at hci
    rw [hci]
    apply ent_eq_of_equiv
    intro i hi j hj
    simp only [four,three,pair,Prod.mk.injEq,Function.comp_apply,e i hi,e j hj]
    tauto
  have hr {α : Type u} (f : G → G → α) :
      ent R (fun i => f (a i.2) (b i.1)) = ent P (fun i => f (a i) (b i)) := by
    refine (congr R (b := fun i => f (a i.2) (b i.2)) ?_).trans
      (h.entR (fun i => f (a i) (b i)))
    intro i hi
    rw [e i hi]
  rw [hs] at ht
  unfold pair Function.comp at ht
  dsimp only [Pi.add_def,Pi.sub_def] at ht
  rw [hr (· + ·),hr (· - ·),hr Prod.mk,
    h.entL a,h.entL b,h.entL c,h.entR a,h.entL (fun i => a i+b i),
    h.entL (fun i => a i+c i),h.entL (fun i => a i-c i),h.entL (fun i => (a i,c i))] at ht
  exact ht

end
end Projections.ExactShin.Cross
