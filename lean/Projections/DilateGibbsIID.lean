import Projections.DilateGibbsDual
import Mathlib.Data.Fintype.Pi

/-! # Independent indexed families and their expectations -/

noncomputable section
open Finset Real
namespace Projections.Dilate.Gibbs
open Projections.Dilate.Dist ExactShin
open scoped Classical

variable {α G : Type} [AddCommGroup G]


def iid (ι : Type) [Fintype ι] (P : Dist α) : Dist (ι → α) where
  raw := {
    supp := Fintype.piFinset (fun _ : ι => P.raw.supp)
    w := fun x => ∏ i, P.raw.w (x i)
    nonneg := fun x => prod_nonneg fun i _ => P.raw.nonneg (x i)
    total := by
      rw [←Finset.prod_univ_sum (fun _ : ι => P.raw.supp) (fun _ x => P.raw.w x)]
      simp [P.raw.total]
    outside := by
      intro x hx
      rw [Fintype.mem_piFinset] at hx
      obtain ⟨i,hi⟩ := not_forall.mp hx
      exact prod_eq_zero (mem_univ _) (P.raw.outside _ hi) }
  pos := fun x hx => prod_pos fun i _ => P.pos _ (Fintype.mem_piFinset.mp hx i)

variable {ι : Type} [Fintype ι]

lemma mem_iid {P : Dist α} {x : ι → α} :
    x ∈ (iid ι P).raw.supp ↔ ∀ i, x i ∈ P.raw.supp := Fintype.mem_piFinset

lemma iid_ev_prod (P : Dist α) (t : ι → α → ℝ) :
    (iid ι P).ev (fun x => ∏ i, t i (x i)) = ∏ i, P.ev (t i) := by
  simp only [ev,FinProb.avg,iid,prod_univ_sum,prod_mul_distrib]

lemma iid_ceval_prod (P : Dist α) (t : ι → α → ℂ) :
    ceval (iid ι P) (fun x => ∏ i, t i (x i)) = ∏ i, ceval P (t i) := by
  simp only [ceval,iid,prod_univ_sum,prod_mul_distrib,Complex.ofReal_prod]

lemma iid_ev_eval (P : Dist α) (i : ι) (t : α → ℝ) :
    (iid ι P).ev (fun x => t (x i)) = P.ev t := by
  have h := iid_ev_prod P (fun j x => if i = j then t x else 1)
  have he (j : ι) : P.ev (fun x => if i = j then t x else 1) = if i = j then P.ev t else 1 := by
    split <;> simp_all only [ev_const]
  simpa only [he,prod_ite_eq,mem_univ,if_true] using h

lemma iid_sum (P : Dist α) (t : α → ℝ) :
    (iid ι P).ev (fun x => ∑ i, t (x i)) = (Fintype.card ι : ℝ) * P.ev t := by
  calc
    _ = ∑ i, (iid ι P).ev (fun x => t (x i)) := by
      simp only [ev,FinProb.avg,Finset.mul_sum]
      rw [sum_comm]
    _ = _ := by simp [iid_ev_eval]

lemma iid_H (P : Dist α) : (iid ι P).H = (Fintype.card ι : ℝ)*P.H := by
  rw [H_ev,H_ev,← iid_sum]
  apply ev_congr
  intro x hx
  change -log (∏ i, P.raw.w (x i)) = _
  rw [log_prod (fun i _ => (P.pos _ (mem_iid.mp hx i)).ne'),Finset.sum_neg_distrib]

def lin (a : ι → ℤ) (x : ι → G) := ∑ i, a i • x i

lemma lin_add (a : ι → ℤ) (x y : ι → G) : lin a (x+y) = lin a x + lin a y := by
  simp [lin,smul_add,Finset.sum_add_distrib]

def primal (a : ι → ℤ) (P : Dist G) : Dist G := (iid ι P).map (lin a)

def trans (a : ι → ℤ) (Q : Dist G) : Dist (ι → G) :=
  (Q.map (fun x i => a i • x)).cv (iid ι Q)

def loss (a : ι → ℤ) (Q : Dist G) := (trans a Q).H - (Fintype.card ι : ℝ) * Q.H

end Projections.Dilate.Gibbs
