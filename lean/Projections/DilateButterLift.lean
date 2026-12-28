import Projections.DilateButterFactor

/-! # Reusing conditional laws through all rows of a Hadamard block

The independent labels on the recoding side need not coincide. On the
comparison side every row uses the same label in a given orientation.
-/
noncomputable section
namespace Projections.Dilate.Butter
open ExactShin Real Projections.Dilate.Dist Projections.Dilate.Split Projections.Dilate.Had
open scoped Classical
variable {G : Type} [AddCommGroup G]

variable {α : Type}

def penalty (U : Dist G) (F : G → Dist G) (V : Dist α) (L : α → Dist G) :=
  U.ev (fun u => V.ev (fun v => ((F u).cv ((L v).sc (-1))).H - (L v).H))

def avg (s : ℕ) (K : G →+ G) (V : Dist α) (L : α → Dist G) :=
  (V.prod V).ev (fun z => h s K (L z.1) (L z.2))

lemma transfer (s : ℕ) (K : G →+ G) (U : Dist G) (F : G → Dist G)
    (V : Dist α) (L : α → Dist G) :
    avg s K U F ≤ avg s K V L + 2*penalty U F V L := by
  let f (u : G) (v : α) := ((F u).cv ((L v).sc (-1))).H - (L v).H
  have hp (z : G × G) (w : α × α) :
      h s K (F z.1) (F z.2) ≤
      h s K (L w.1) (L w.2) + f z.1 w.1 + f z.2 w.2 := by
    unfold f
    linarith only [h_channel s K (F z.1) (F z.2) (L w.1) (L w.2)]
  have he (z : G × G) :
      h s K (F z.1) (F z.2) ≤ avg s K V L + V.ev (f z.1) + V.ev (f z.2) := by
    have hx := (V.prod V).ev_mono (fun w _ => hp z w)
    simp only [ev_prod,ev,FinProb.avg_add,FinProb.avg_const] at hx
    simpa only [avg,ev_prod,ev] using hx
  have hh := (U.prod U).ev_mono (fun z _ => he z)
  simp only [ev_prod,ev,FinProb.avg_add,FinProb.avg_const] at hh
  rw [two_mul]
  change avg s K U F ≤ avg s K V L +
    (U.ev (fun u => V.ev (f u)) + U.ev (fun u => V.ev (f u)))
  simpa only [avg,ev_prod,ev,add_assoc] using hh

lemma penalty_prod (U : Dist G) (F : G → Dist G)
    (V : Dist α) (L : α → Dist G) :
    penalty (U.prod U) (fun z => (F z.1).prod (F z.2)) V (fun v => (L v).prod (L v)) =
    2*penalty U F V L := by
  have he (x y : G) (v : α) :
      (((F x).prod (F y)).cv (((L v).prod (L v)).sc (-1))).H - ((L v).prod (L v)).H =
      (((F x).cv ((L v).sc (-1))).H - (L v).H) +
      (((F y).cv ((L v).sc (-1))).H - (L v).H) := by
    rw [sc_prod,cv_prod,H_prod,H_prod]
    ring
  simp only [penalty,ev_prod,he,ev,FinProb.avg_add,FinProb.avg_const,two_mul]

theorem lift (s : ℕ) (J K : G →+ G) (W U : Dist G) (F : G → Dist G)
    (hF : U.joint F = obs J W) (V : Dist α) (L : α → Dist G) :
    h s (J.comp K) W W + 2*W.H ≤
      2*U.H + avg s K V L + 2*penalty U F V L := by
  induction s generalizing G with
  | zero =>
    have hh : h 0 (J.comp K) W W + 2*W.H ≤ 2*U.H + avg 0 K U F :=
      recovery J K W U F hF
    linarith only [hh,transfer 0 K U F V L]
  | succ s ih =>
    have hh := ih (liftMap J) (step K) (W.prod W) (U.prod U)
      (fun z => (F z.1).prod (F z.2)) (retensor J W U F hF) (fun v => (L v).prod (L v))
    rw [H_prod,H_prod,penalty_prod] at hh
    have he : avg (s+1) K V L =
        avg s (step K) V (fun v => (L v).prod (L v)) / 2 := by
      simp only [avg,h_succ,div_eq_inv_mul,ev,FinProb.avg_mul]
    rw [h_succ,compose,he]
    linarith only [hh]

end Projections.Dilate.Butter
