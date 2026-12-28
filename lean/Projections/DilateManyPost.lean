import Projections.DilateManyOpt

namespace Projections.Dilate.Many

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist

namespace Copies
variable {n : ℕ} (s : Copies G F n)


theorem mix_cond (P : Dist G) (B : Dist F) (a : ℤ) :
    (((s.dup P).sc a).cv B).H ≤
      (s.probe P).ev (fun u => (((s.post P u).sc a).cv B).H) + ((s.probe P).H - P.H) := by
  have h := (s.probe P).mixture_processing (fun u => (s.post P u).prod B)
    (fun z => a • z.1+z.2)
  have he : (s.probe P).bind (fun u => (s.post P u).prod B) = (s.dup P).prod B := by
    conv_rhs => rw [← s.post_bind P]
    ext t
    simp only [ev_prod,ev_bind]
  have hm (X : Dist F) : (X.prod B).map (fun z => a • z.1+z.2) = (X.sc a).cv B := by
    ext t
    simp only [ev_map,ev_prod,ev_sc,ev_cv]
  rw [he] at h
  simp only [H_prod,hm,ev,FinProb.avg_add,FinProb.avg_const] at h
  linarith only [h,s.post_H P]

def charge (Q : Dist G) (S : Dist F) :=
  (s.probe Q).ev (fun u => d (s.post Q u) S)

theorem charge_ev (Q : Dist G) (K : Terms F) :
    (s.probe Q).ev (fun u => cost (s.post Q u) K) = fee (s.charge Q) K := by
  induction K with
  | nil => exact ev_const _ _
  | cons z K ih =>
    unfold cost at *
    rw [fee]
    simp only [fee,ev,FinProb.avg_add]
    exact congrArg (_ + ·) ih

theorem root {r : ℕ} (Q : Dist G) {K : Terms F} (hK : small r K) :
    gain (s.dup Q) K ≤ opt K.length r * fee (s.charge Q) K := by
  have e := s.mix_cond Q (mix (point 0) K) 1
  simp only [sc_one,← mix_left,cv_zero] at e
  have h := (s.probe Q).ev_mono (fun u _ => opt_spec (s.post Q u) rfl hK)
  unfold gain at *
  rw [← charge_ev]
  simp only [ev,FinProb.avg_sub,FinProb.avg_mul] at h
  linarith only [h,e,s.post_H Q]

theorem charge_bound (Q P : Dist G) :
    (s.probe P).ev (fun v => s.charge Q (s.post P v)) + d (s.probe Q) (s.probe P)
    ≤ (n+1:ℝ) * d Q P := by
  have e := Split.project (f:=s.f) (Joins.prod false (s.probe Q) (s.probe P))
  change ((s.probe Q).cv (s.probe P)).H - M (s.probe Q) (s.probe P) +
    ((s.probe Q).prod (s.probe P)).ev (fun z => D false (s.post Q z.1) (s.post P z.2))
    ≤ D false Q P + D false (s.dup Q) (s.dup P) at e
  simp only [D_false,s.dup_d,ev_prod] at e
  unfold charge
  rw [ev_swap]
  unfold d at *
  linarith only [e]

end Copies

end
end Projections.Dilate.Many

