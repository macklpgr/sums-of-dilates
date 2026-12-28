import Projections.DilateCost
import Projections.ExactShinSelector

/-! # Uniform measures on finite sets and the cost of addition -/
noncomputable section
namespace Projections.Dilate
open ExactShin Real Finset Projections.Dilate.Dist
open scoped Classical
variable {G : Type} [AddCommGroup G]

variable {α : Type}

def Dist.uniform (A : Finset α) (hA : A.Nonempty) : Dist α where
  raw := ExactShin.uniform A hA
  pos := by
    intro a ha
    have hp : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
    simp only [ExactShin.uniform] at ha ⊢
    rw [if_pos ha]
    exact inv_pos.mpr hp

theorem Dist.H_uniform (A : Finset α) (hA : A.Nonempty) :
    (Dist.uniform A hA).H = log A.card := uniform_id A hA

def dilates (a b : ℤ) (A B : Finset G) :=
  (A ×ˢ B).image (fun x => a • x.1 + b • x.2)

theorem mem_dilates {a b : ℤ} {A B : Finset G} {x y : G} (hx : x ∈ A) (hy : y ∈ B) :
    a • x + b • y ∈ dilates a b A B :=
  mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

theorem mem_sums {A B : Finset G} {x y : G} (hx : x ∈ A) (hy : y ∈ B) :
    x + y ∈ dilates 1 1 A B := by simpa using mem_dilates (a:=1) (b:=1) hx hy

theorem dilates_nonempty {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) (a b : ℤ) :
    (dilates a b A B).Nonempty := (hA.product hB).image _

omit [AddCommGroup G] in
theorem M_uniform {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    M (Dist.uniform A hA) (Dist.uniform B hB) = (log A.card+log B.card)/2 := by
  rw [M,H_uniform,H_uniform]

theorem D_uniform {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    D true (Dist.uniform A hA) (Dist.uniform B hB) ≤
      log (dilates 1 1 A B).card - (log A.card + log B.card)/2 := by
  apply D_le
  intro W h
  rw [M_uniform]
  refine sub_le_sub ?_ le_rfl
  unfold Dist.out
  rw [H_map]
  refine ent_bound _ _ _ _ (fun i hi => ?_) le_rfl
  have hx : i.1 ∈ (W.map Prod.fst).raw.supp := mem_map.mpr ⟨i,hi,rfl⟩
  have hy : i.2 ∈ (W.map Prod.snd).raw.supp := mem_map.mpr ⟨i,hi,rfl⟩
  rw [h.left] at hx
  rw [h.right] at hy
  exact mem_sums hx hy

end Projections.Dilate
