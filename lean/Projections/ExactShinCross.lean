import Projections.ExactShinEntropy

/-! # Comparing entropies of sums and differences by conditional copying -/

namespace Projections.ExactShin.Cross

noncomputable section
universe u
variable {Ω G α β : Type u} [AddCommGroup G] (P : FinProb Ω)

def pair (a : Ω → α) (b : Ω → β) (i : Ω) := (a i, b i)

lemma subadd (a : Ω → α) (b : Ω → β) :
    ent P (pair a b) ≤ ent P a + ent P b := by
  have h := ent_submod (P := P) (z := fun _ => (PUnit.unit : PUnit.{u+1}))
    (f := a) (g := b) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
  rw [ent_const] at h
  unfold pair
  linarith

lemma congr {a b : Ω → α} (h : ∀ i ∈ P.supp, a i = b i) : ent P a = ent P b :=
  ent_eq_of_equiv fun i hi j hj => by rw [h _ hi, h _ hj]

def book (a b c d u v : Ω → G) := pair (pair a (pair b (pair c d))) (pair u v)

lemma oneSide (a b c d u v : Ω → G)
    (e : ∀ i ∈ P.supp, a i + b i = u i + v i) :
    ent P (book a b c d u v) ≤
      ent P a + ent P (u + c) + ent P c + ent P (d - (u - a)) +
      ent P v + ent P (pair d b) - ent P (d - b) - ent P (c + (u - a)) := by
  let C := c + (u - a)
  let L := d - (u - a)
  let F := pair a (u + c)
  let M := pair c (pair L v)
  let J := pair M (pair d b)
  have eu (i) (h : i ∈ P.supp) : u i - a i = b i - v i := by
    rw [sub_eq_sub_iff_add_eq_add, ← e _ h, add_comm]
  have hC i : C i = (u + c) i - a i := by simp only [C,Pi.add_apply,Pi.sub_apply]; abel
  have hD i (h : i ∈ P.supp) : (d - b) i = L i - v i := by
    simp only [L,Pi.sub_apply,eu _ h]; abel
  have h₁ : Factors P C F := by
    intro i _ j _ h
    obtain ⟨h,k⟩ := Prod.mk.inj h
    rw [hC i,hC j,h,k]
  have h₂ : Factors P C J := by
    intro i hi j hj h
    simp only [J,M,pair,Prod.mk.injEq] at h
    simp only [C,Pi.add_apply,Pi.sub_apply,eu _ hi,eu _ hj,h.1.1,h.1.2.2,h.2.2]
  have h₃ : Factors P (d-b) M := by
    intro i hi j hj h
    simp only [M,pair,Prod.mk.injEq] at h
    rw [hD _ hi,hD _ hj,h.2.1,h.2.2]
  have h₄ : Factors P (d-b) (pair d b) := by
    intro i _ j _ h
    obtain ⟨h,k⟩ := Prod.mk.inj h
    simp only [Pi.sub_apply,h,k]
  have ht : Factors P (book a b c d u v) (pair F J) := by
    intro i hi j hj h
    simp only [F,J,M,pair,Prod.mk.injEq] at h
    have hu : u i = u j := by
      have k := h.1.2
      simp only [Pi.add_apply,h.2.1.1,add_left_inj] at k
      exact k
    simp only [book,pair,hu,h.1.1,h.2.1.1,h.2.1.2.2,h.2.2.1,h.2.2.2]
  have hf := ent_submod h₁ h₂
  have hg := ent_submod h₃ h₄
  have hi := ent_le_of_factor ht
  have ha := subadd P a (u+c)
  have hb := subadd P c (pair L v)
  have hc := subadd P L v
  change ent P (book a b c d u v) ≤ ent P a + ent P (u+c) + ent P c + ent P L +
    ent P v + ent P (pair d b) - ent P (d-b) - ent P C
  change 0 ≤ ent P F + ent P J - ent P C - ent P (pair F J) at hf
  change 0 ≤ ent P M + ent P (pair d b) - ent P (d-b) - ent P J at hg
  change ent P F ≤ _ at ha
  change ent P M ≤ _ at hb
  linarith

lemma twoSides (a b c d u v : Ω → G)
    (e : ∀ i ∈ P.supp, a i + b i = u i + v i) :
    2 * ent P (book a b c d u v) ≤
      ent P a + ent P b + ent P c + ent P d + ent P u + ent P v +
      ent P (u + c) + ent P (d + v) +
      ent P (pair d b) + ent P (pair a c) - ent P (d - b) - ent P (a - c) := by
  have h₁ := oneSide P a b c d u v e
  have h₂ := oneSide P b a d c v u (fun i hi => by rw [add_comm, e i hi, add_comm])
  have h₃ : ent P (book b a d c v u) = ent P (book a b c d u v) := by
    apply ent_eq_of_equiv
    simp only [book,pair,Prod.mk.injEq]
    tauto
  have h₄ : ent P (pair c a) = ent P (pair a c) := by
    apply ent_eq_of_equiv
    simp [pair,and_comm]
  have h₅ : ent P (c-a) = ent P (a-c) := by
    apply ent_eq_of_equiv
    intro i _ j _
    simp only [Pi.sub_apply]
    rw [← neg_sub (a i), ← neg_sub (a j), neg_inj]
  have h₆ : ent P (d + (v-b)) = ent P (d - (u-a)) := by
    apply congr
    intro i hi
    simp only [Pi.add_apply,Pi.sub_apply]
    have he := e i hi
    rw [sub_eq_add_neg,sub_eq_add_neg,sub_eq_add_neg,add_right_inj]
    rw [← sub_eq_add_neg,← sub_eq_add_neg,neg_sub,sub_eq_sub_iff_add_eq_add,add_comm,← he,add_comm]
  have h₇ : ent P (c - (v-b)) = ent P (c + (u-a)) := by
    apply congr
    intro i hi
    simp only [Pi.add_apply,Pi.sub_apply]
    rw [sub_eq_add_neg,neg_sub,add_right_inj,sub_eq_sub_iff_add_eq_add,add_comm,e _ hi,add_comm]
  rw [h₃,h₄,h₅,h₆,h₇,add_comm v d] at h₂
  linarith

end
end Projections.ExactShin.Cross
