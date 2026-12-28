import Projections.DilateGibbsFiber

/-! # From linear-form and transpose collisions to full support sizes -/

noncomputable section
open Finset Real
namespace Projections.Dilate.Gibbs
open Projections.Dilate.Dist ExactShin
open scoped Classical

variable {α G : Type} [AddCommGroup G]

variable {ι : Type} [Fintype ι]


def spread (A : Finset G) := log (dilates 1 1 A A).card - log A.card

lemma d_uniform (A : Finset G) (hA : A.Nonempty) :
    d (Dist.uniform A hA) (Dist.uniform A hA) ≤ spread A := by
  apply le_trans (d_le_D true _ _)
  unfold spread
  linarith only [D_uniform hA hA]

lemma spread_nonneg (A : Finset G) (hA : A.Nonempty) : 0 ≤ spread A :=
  (d_nonneg _ _).trans (d_uniform A hA)

lemma primal_card (A : Finset G) (hA : A.Nonempty) (a : ι → ℤ) :
    let P := Dist.uniform A hA
    log (primal a P).raw.supp.card ≤
      -log (collision (primal a P)) + (Fintype.card ι : ℝ)*spread A := by
  let P := Dist.uniform A hA
  have he := card_image (iid ι P) ((flat_uniform A hA).iid ι) (lin a) (lin_add a)
    (Fintype.piFinset (fun _ : ι => dilates 1 1 A A)) (by
      intro x hx y hy
      apply Fintype.mem_piFinset.mpr
      exact fun i => mem_sums (mem_iid.mp hx i) (mem_iid.mp hy i))
  rw [Fintype.card_piFinset,prod_const,card_univ,Nat.cast_pow,log_pow,iid_H] at he
  unfold P at he
  rw [H_uniform] at he
  dsimp only [primal,spread]
  linarith only [he]

lemma roll_card (A : Finset G) (hA : A.Nonempty) (w : List ℤ) :
    let P := Dist.uniform A hA
    log (Many.roll P (point 0) w).raw.supp.card ≤
      -log (collision (Many.roll P (point 0) w)) + (w.length : ℝ)*spread A := by
  simpa only [primal_roll,Fintype.card_fin] using primal_card A hA w.get

def transMap (a : ι → ℤ) (z : G × (ι → G)) (i : ι) := a i • z.1+z.2 i

omit [Fintype ι] in
lemma transMap_add (a : ι → ℤ) (x y : G × (ι → G)) :
    transMap a (x+y) = transMap a x + transMap a y := by
  funext i
  simp [transMap,smul_add]
  abel

lemma trans_eq (a : ι → ℤ) (P : Dist G) : trans a P =
    (P.prod (iid ι P)).map (transMap a) := by
  ext t
  simp only [trans,ev_cv,ev_map,ev_prod]
  rfl

lemma trans_card (A : Finset G) (hA : A.Nonempty) (a : ι → ℤ) :
    let P := Dist.uniform A hA
    log (trans a P).raw.supp.card ≤
      -log (collision (trans a P)) + (1+Fintype.card ι)*spread A := by
  let P := Dist.uniform A hA
  let B := dilates 1 1 A A
  have hs : 0 < (B.card : ℝ) := by exact_mod_cast card_pos.mpr (dilates_nonempty hA hA 1 1)
  have hp := flat_uniform A hA
  have he := card_image (P.prod (iid ι P)) (hp.prod (hp.iid ι))
    (transMap a) (transMap_add a) (B ×ˢ Fintype.piFinset (fun _ : ι => B)) (by
      intro x hx y hy
      obtain ⟨hx₁,hx₂⟩ := mem_prod.mp hx
      obtain ⟨hy₁,hy₂⟩ := mem_prod.mp hy
      exact mem_product.mpr ⟨mem_sums hx₁ hy₁,Fintype.mem_piFinset.mpr fun i =>
        mem_sums (mem_iid.mp hx₂ i) (mem_iid.mp hy₂ i)⟩)
  rw [card_product,Fintype.card_piFinset,prod_const,card_univ,Nat.cast_mul,Nat.cast_pow,
    log_mul hs.ne' (pow_ne_zero _ hs.ne'),log_pow,H_prod,iid_H,←trans_eq] at he
  unfold P B at he
  rw [H_uniform] at he
  dsimp only [spread]
  linarith only [he]

end Projections.Dilate.Gibbs
