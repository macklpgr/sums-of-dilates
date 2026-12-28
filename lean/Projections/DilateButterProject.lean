import Projections.DilateButterLift

/-! # The projection bound for ordinary independent addition -/
noncomputable section
namespace Projections.Dilate.Butter
open ExactShin Real Projections.Dilate.Dist Projections.Dilate.Split Projections.Dilate.Had
open scoped Classical
variable {G : Type} [AddCommGroup G]

lemma penalty_self (P : Dist (G × G)) :
    penalty (P.map Prod.fst) P.given (P.map Prod.fst) P.given ≤ self P := by
  have hd := Dyad.difference P
  simp only [Dyad.labels,ev_prod,Dyad.fibre_diff] at hd
  have hh : penalty (P.map Prod.fst) P.given (P.map Prod.fst) P.given =
      (P.map Prod.fst).ev (fun z => (P.map Prod.fst).ev (fun u =>
        ((P.given z).cv ((P.given u).sc (-1))).H)) - (P.map Prod.fst).ev (fun u => (P.given u).H) := by
    simp only [penalty,ev,FinProb.avg_sub,FinProb.avg_const]
  rw [hh,H_given,self]
  linarith only [hd]

lemma avg_test (s : ℕ) (P : Dist (G × G)) :
    avg s (AddMonoidHom.id G) (P.map Prod.fst) P.given =
      (Dyad.labels P).ev (fun z => test s (P.given z.1) (P.given z.2)) +
        (P.H - (P.map Prod.fst).H) := by
  let U := Dyad.labels P
  let J := AddMonoidHom.id G
  have hm := ev_M (P:=P) (Q:=P)
    (show Joins false (P.map Prod.fst) (P.map Prod.fst) U from Joins.prod _ _ _)
  rw [M_self,M_self] at hm
  have he : U.ev (fun z => h s J (P.given z.1) (P.given z.2)) =
      U.ev (fun z => h s J (P.given z.2) (P.given z.1)) := by
    unfold U Dyad.labels
    rw [ev_prod,ev_prod]
    exact ev_swap _ _ _
  change U.ev (fun z => h s J (P.given z.1) (P.given z.2)) = U.ev _ + _
  simp only [test,ev,div_eq_inv_mul,FinProb.avg_mul,FinProb.avg_add,
    FinProb.avg_sub] at hm he ⊢
  linarith only [hm,he]

lemma block_bound (J : G →+ G) (W : Dist G) (s : ℕ) {C : ℝ}
    (hc : 0 ≤ C) (he : best s ≤ C) :
    C * d (bg J W) (bg J W) + (Dyad.labels (obs J W)).ev
      (fun z => test s ((obs J W).given z.1) ((obs J W).given z.2)) ≤ 2*C*d W W := by
  let P := obs J W
  let L := Dyad.labels P
  have hh : Joins false (W.cv (W.map (-J : G →+ G))) (W.cv (W.map (-J : G →+ G))) L := by
    unfold L Dyad.labels P
    rw [first_obs]
    exact Joins.prod _ _ _
  have hp := Split.project (m:=false) (P:=W) (Q:=W) (L:=W) (T:=W) (f:=-J) hh
  rw [D_false,M_self] at hp
  simp only [D_false] at hp
  have hm (z : G × G) : test s (P.given z.1) (P.given z.2) ≤
      C*d (P.given z.1) (P.given z.2) :=
    (test_spec _ _ _).trans (mul_le_mul_of_nonneg_right he (d_nonneg _ _))
  have ht := L.ev_mono (fun z _ => hm z)
  unfold ev at ht
  rw [FinProb.avg_mul] at ht
  have hu : L.out.H - (W.cv (W.map (-J : G →+ G))).H = d (bg J W) (bg J W) := by
    unfold L Dyad.labels P
    rw [first_obs,d,M_self]
    rfl
  rw [hu] at hp
  change d (bg J W) (bg J W) + L.ev (fun z => d (P.given z.1) (P.given z.2)) ≤ _ at hp
  linarith only [ht,mul_le_mul_of_nonneg_left hp hc]

theorem step_bound (J : G →+ G) (W : Dist G) (s : ℕ) {C : ℝ}
    (hc : 0 ≤ C) (he : best s ≤ C) :
    C * d (bg J W) (bg J W) + h s J W W - (bg J W).H ≤ (2*C+8)*d W W := by
  let P := obs J W
  have hl := lift s J (AddMonoidHom.id G) W (P.map Prod.fst) P.given P.joint_given
    (P.map Prod.fst) P.given
  rw [avg_test] at hl
  have ht : J.comp (AddMonoidHom.id G) = J := rfl
  rw [ht] at hl
  have hp : P.H = W.H+W.H := cost_obs J W
  have hf : (P.map Prod.fst) = bg J W := first_obs J W
  have hm := (penalty_self P).trans (self_obs J W)
  rw [hp] at hl
  have ha := congrArg Dist.H hf
  linarith only [hl,ha,hm,block_bound J W s hc he]

end Projections.Dilate.Butter
