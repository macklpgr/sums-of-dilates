import Projections.DilateGibbsBSG

/-! # A finite Gibbs law symmetric in three coordinates of sum zero -/

noncomputable section
open Finset Real
namespace Projections.Dilate.Gibbs
open Projections.Dilate.Dist ExactShin
open scoped Classical

variable {α G : Type} [AddCommGroup G]

lemma ev_sum [Fintype α] (P : Dist α) (f : α → ℝ) :
    P.ev f = ∑ x, P.raw.w x * f x := by
  apply sum_subset (subset_univ _)
  intro x _ hx
  rw [P.raw.outside _ hx,zero_mul]

lemma invariant [Fintype α] (P : Dist α) (f : α → α)
    (hi : Function.Involutive f) (h : ∀ x, P.raw.w (f x) = P.raw.w x) :
    P.map f = P := by
  ext g
  rw [ev_map,ev_sum,ev_sum]
  exact Fintype.sum_equiv (hi.toPerm) _ _ fun x => by
    change P.raw.w x*g (f x) = P.raw.w (f x)*g (f x)
    rw [h]

structure Admissible (f : G → ℝ) : Prop where
  zero : f 0 = 1
  nonneg : ∀ x, 0 ≤ f x
  le : ∀ x, f x ≤ 1

def potential (f : G → ℝ) (x : G) := -log (f x)

def tri (f : G → ℝ) (z : G × G) := (f z.1)^2*(f z.2)^2*(f (-z.1-z.2))^2

variable [Fintype G] {f : G → ℝ}

def mass (f : G → ℝ) := ∑ x, f x
def partition (f : G → ℝ) := ∑ z, tri f z

lemma mass_pos (h : Admissible f) : 0 < mass f := by
  apply sum_pos' (fun i _ => h.nonneg i)
  exact ⟨0,mem_univ _,by rw [h.zero]; exact one_pos⟩

omit [Fintype G] in
lemma tri_nonneg (f : G → ℝ) (z : G × G) : 0 ≤ tri f z := by unfold tri; positivity

lemma part_pos (h : Admissible f) : 0 < partition f := by
  apply sum_pos' (fun i _ => tri_nonneg f i)
  exact ⟨(0,0),mem_univ _,by simp [tri,h.zero]⟩

def pair (h : Admissible f) : Dist (G × G) where
  raw := {
    supp := univ.filter fun z => 0 < tri f z
    w := fun z => tri f z / partition f
    nonneg := fun z => div_nonneg (tri_nonneg _ _) (part_pos h).le
    total := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      have he : ∑ z ∈ univ.filter (fun z => 0 < tri f z), tri f z = partition f := by
        apply sum_subset (filter_subset _ _)
        intro z hz hn
        exact le_antisymm (le_of_not_gt fun hp => hn (mem_filter.mpr ⟨hz,hp⟩))
          (tri_nonneg _ _)
      rw [he,← div_eq_mul_inv,div_self (part_pos h).ne']
    outside := by
      intro z hz
      have he : tri f z = 0 := le_antisymm (le_of_not_gt fun hp =>
        hz (mem_filter.mpr ⟨mem_univ _,hp⟩)) (tri_nonneg _ _)
      rw [he,zero_div] }
  pos := fun _ hz => div_pos (mem_filter.mp hz).2 (part_pos h)

def marginal (h : Admissible f) := (pair h).map Prod.fst

lemma swap (h : Admissible f) : (pair h).map Prod.swap = pair h := by
  apply invariant _ _ Prod.swap_swap
  rintro ⟨x,y⟩
  simp only [pair,tri,Prod.fst_swap,Prod.snd_swap]
  rw [show -y-x = -x-y by abel,mul_comm (f y ^ 2)]

def reflect (y x : G) := -y-x

lemma reflect_weight (h : Admissible f) (y x : G) :
    (pair h).raw.w (y,reflect y x) = (pair h).raw.w (y,x) := by
  simp only [pair,tri,reflect,sub_sub_cancel]
  ring

lemma reflect_cond (h : Admissible f) {y : G} (hy : y ∈ (marginal h).raw.supp) :
    ((pair h).given y).map (reflect y) = (pair h).given y := by
  apply invariant _ _ (fun x => sub_sub_cancel _ _)
  intro x
  apply mul_left_cancel₀ ((marginal h).pos y hy).ne'
  exact ((pair h).given_weight y _).trans ((reflect_weight h y x).trans
    ((pair h).given_weight y _).symm)

lemma snd (h : Admissible f) : (pair h).map Prod.snd = marginal h := by
  unfold marginal
  exact (Dist.map_map (pair h) Prod.swap Prod.fst).symm.trans (congrArg (fun P : Dist (G × G) =>
    P.map Prod.fst) (swap h))

lemma third (h : Admissible f) : (pair h).map (fun z => -z.1-z.2) = marginal h := by
  have hi : (pair h).map (fun z => (z.1,-z.1-z.2)) = pair h := by
    apply invariant _ _ (fun z => Prod.ext rfl (sub_sub_cancel _ _))
    exact fun z => reflect_weight h z.1 z.2
  have he := congrArg (fun P : Dist (G × G) => P.map Prod.snd) hi
  rw [Dist.map_map,snd] at he
  exact he

end Projections.Dilate.Gibbs
