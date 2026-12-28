import Projections.ExactShinIndependent
import Mathlib.Data.Finset.Union

/-! # Finite distributions for integer dilations

We keep exactly the positive atoms.  Equality is tested against real-valued
functions, so products and transformations can be rearranged before taking entropy.
-/

namespace Projections.Dilate

open ExactShin Real Finset
open scoped Classical
noncomputable section

structure Dist (α : Type) where
  raw : FinProb α
  pos : ∀ x ∈ raw.supp, 0 < raw.w x

variable {α β γ : Type}

namespace Dist

abbrev ev (P : Dist α) := P.raw.avg
def H (P : Dist α) : ℝ := ent P.raw id

def point (x : α) : Dist α where
  raw := {
    supp := {x}
    w := fun y => if y = x then 1 else 0
    nonneg := fun _ => by split <;> simp
    total := by simp
    outside := fun _ h => by simp_all }
  pos := by simp

def map (P : Dist α) (f : α → β) : Dist β where
  raw := {
    supp := P.raw.supp.image f
    w := P.raw.push f
    nonneg := P.raw.push_nonneg f
    total := P.raw.push_total f
    outside := by
      intro y hy
      apply sum_eq_zero
      intro x hx
      obtain ⟨hx1,rfl⟩ := mem_filter.mp hx
      exact (hy (mem_image_of_mem f hx1)).elim }
  pos := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact P.raw.push_pos f x hx (P.pos x hx)

def prod (P : Dist α) (Q : Dist β) : Dist (α × β) where
  raw := {
    supp := P.raw.supp ×ˢ Q.raw.supp
    w := fun x => P.raw.w x.1 * Q.raw.w x.2
    nonneg := fun _ => mul_nonneg (P.raw.nonneg _) (Q.raw.nonneg _)
    total := by
      rw [sum_product]
      simp only [← mul_sum, Q.raw.total, mul_one, P.raw.total]
    outside := by
      intro x hx
      rw [mem_product] at hx
      by_cases h : x.1 ∈ P.raw.supp
      · rw [Q.raw.outside _ (fun he => hx ⟨h, he⟩), mul_zero]
      · rw [P.raw.outside _ h, zero_mul] }
  pos := by
    intro x hx
    obtain ⟨h,k⟩ := mem_product.mp hx
    exact mul_pos (P.pos _ h) (Q.pos _ k)

def joint (P : Dist α) (K : α → Dist β) : Dist (α × β) where
  raw := {
    supp := (P.raw.supp.sigma (fun a => (K a).raw.supp)).image
      (fun x : Σ _ : α, β => (x.1,x.2))
    w := fun x => P.raw.w x.1 * (K x.1).raw.w x.2
    nonneg := fun _ => mul_nonneg (P.raw.nonneg _) ((K _).raw.nonneg _)
    total := by
      rw [sum_image (fun ⟨a,b⟩ _ ⟨c,d⟩ _ h => by simp at h; simp [h]), sum_sigma]
      simp only [← mul_sum, FinProb.total, mul_one]
    outside := by
      intro x hx
      by_cases h : x.1 ∈ P.raw.supp
      · have hh : x.2 ∉ (K x.1).raw.supp :=
          fun k => hx (mem_image.mpr ⟨⟨x.1,x.2⟩,mem_sigma.mpr ⟨h,k⟩,rfl⟩)
        rw [(K x.1).raw.outside _ hh, mul_zero]
      · rw [P.raw.outside _ h, zero_mul] }
  pos := by
    intro x hx
    obtain ⟨⟨a,b⟩,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨h,k⟩ := mem_sigma.mp hz
    exact mul_pos (P.pos _ h) ((K a).pos _ k)

def bind (P : Dist α) (K : α → Dist β) := (P.joint K).map Prod.snd

end Dist

variable {G : Type} [AddCommGroup G]

def Dist.cv (P Q : Dist G) := (P.prod Q).map (fun z => z.1 + z.2)
def Dist.sc (P : Dist G) (a : ℤ) := P.map (a • ·)
def Dist.rep (P : Dist G) : ℕ → Dist G
  | 0 => .point 0
  | n+1 => (P.rep n).cv P

def M (P Q : Dist G) := (P.H + Q.H) / 2
def d (P Q : Dist G) := (P.cv Q).H - M P Q
def R (a b : ℤ) (P Q : Dist G) :=
  (((P.sc a).cv (Q.sc b)).H + ((P.sc b).cv (Q.sc a)).H)/2 - M P Q

/-- The true flag allows arbitrary couplings. The false flag requires independence. -/
structure Joins (m : Bool) (P Q : Dist G) (W : Dist (G × G)) : Prop where
  left : W.map Prod.fst = P
  right : W.map Prod.snd = Q
  ind : m = false → W = P.prod Q

def Dist.out (W : Dist (G × G)) := W.map (fun z => z.1 + z.2)

def cap (m : Bool) (P Q : Dist G) : ℝ :=
  sSup {x | ∃ W : Dist (G × G), Joins m P Q W ∧ x = W.out.H}

def D (m : Bool) (P Q : Dist G) := cap m P Q - M P Q

def noise (P Q : Dist G) := (P.cv Q).cv ((P.cv Q).sc (-1))
def Z (P Q : Dist G) (n : ℕ) := (noise P Q).rep n

end
end Projections.Dilate

