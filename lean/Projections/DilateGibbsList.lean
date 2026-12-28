import Projections.DilateGibbsLinear
import Projections.DilateManyDigits

/-! # Translation to the list-based dilate API -/

noncomputable section
open Finset Real
namespace Projections.Dilate.Gibbs
open Projections.Dilate.Dist ExactShin
open scoped Classical

variable {α G : Type} [AddCommGroup G]


lemma iid_succ (P : Dist α) (n : ℕ) :
    (P.prod (iid (Fin n) P)).map (Fin.consEquiv (fun _ : Fin (n+1) => α)) =
      iid (Fin (n+1)) P := by
  ext t
  rw [ev_map]
  apply sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => α))
  · intro z
    rw [mem_prod,mem_iid,mem_iid,Fin.forall_fin_succ]
    simp
  · intro z _
    simp [iid,Dist.prod,Fin.prod_univ_succ]

lemma primal_roll (P : Dist G) (w : List ℤ) :
    primal w.get P = Many.roll P (point 0) w := by
  induction w with
  | nil =>
    ext t
    rw [primal,ev_map,Many.roll,ev_point]
    simp [lin,ev_const]
  | cons a w ih =>
    rw [Many.roll,←ih]
    ext t
    rw [primal,ev_map]
    change (iid (Fin (w.length + 1)) P).ev _ = _
    rw [←iid_succ,ev_map,ev_prod,ev_cv,ev_sc]
    apply P.ev_congr
    intro x _
    rw [primal,ev_map]
    apply ev_congr
    intro y _
    change t (∑ i : Fin (w.length + 1), (a::w).get i •
      (Fin.consEquiv (fun _ : Fin (w.length + 1) => G) (x,y)) i) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ,List.get_cons_zero]
    rfl

lemma primal_base (P : Dist G) (w : List ℤ) :
    P.cv (primal w.get P) = Many.roll P P w := by
  rw [primal_roll,←Many.roll_left,cv_zero]

namespace Pairing

variable {T : Type} [AddCommGroup T] (B : Pairing G T) [Fintype G] [Fintype T]
include B

theorem roll (A : Finset G) (hA : A.Nonempty) :
    let P := Dist.uniform A hA
    ∃ Q : Dist T, d Q Q ≤ 24*d P P ∧ ∀ w : List ℤ,
      -log (collision (Many.roll P (point 0) w)) ≤
        P.H + 24*(1+w.length)*d P P + loss w.get Q := by
  obtain ⟨Q,hd,he⟩ := B.both A hA
  refine ⟨Q,hd,fun w => ?_⟩
  simpa only [Fintype.card_fin,primal_roll] using (he _ w.get).1

theorem roll_trans (A : Finset G) (hA : A.Nonempty) :
    let P := Dist.uniform A hA
    ∃ Q : Dist T, d Q Q ≤ 24*d P P ∧ ∀ w : List ℤ,
      -log (collision (trans w.get P)) - (w.length : ℝ)*P.H ≤
        24*(1+2*(w.length : ℝ))*d P P + ((Many.roll Q Q w).H-Q.H) := by
  obtain ⟨Q,hd,he⟩ := B.both A hA
  refine ⟨Q,hd,fun w => ?_⟩
  simpa only [Fintype.card_fin,primal_base] using (he _ w.get).2

end Pairing

end Projections.Dilate.Gibbs
