import Projections.DilateAnchorBound

namespace Projections.Dilate.Anchor

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist Projections.Dilate.Many


namespace Aux
variable {n : ℕ} (s : Copies G F n)

/-- An arbitrary central law L in the free coordinates and P in the pivot.
Auxiliary rows continue to be pure products. -/
def coarse (P : Dist G) (L : Dist F) := P.cv (L.map s.f)
def law (P : Dist G) (L : Dist F) := (Split.observe P L s.f).given
def charge (P : Dist G) (L X : Dist F) :=
  (coarse s P L).ev (fun u => d (law s P L u) X)
def bill (P : Dist G) (L : Dist F) (A : Dist G) :=
  6 * (s.probe A).ev (fun u => charge s P L (s.post A u)) + ((s.probe A).H-A.H)

theorem law_bind (P : Dist G) (L : Dist F) : (coarse s P L).bind (law s P L) = L := by
  rw [coarse,law,← Split.observe_fst,Dist.bind_given,Split.observe_snd]

theorem law_mix (P : Dist G) (L : Dist F) (K : Terms F) :
    gain L K ≤ (coarse s P L).ev (fun u => gain (law s P L u) K) := by
  let B := Many.mix (point 0) K
  have h := (coarse s P L).mixture_processing (fun u => (law s P L u).prod B)
    (fun z => z.1+z.2)
  have he : (coarse s P L).bind (fun u => (law s P L u).prod B) = L.prod B := by
    conv_rhs => rw [← law_bind s P L]
    ext t
    simp only [ev_prod,ev_bind]
  have hm (X : Dist F) : (X.prod B).map (fun z => z.1+z.2) = Many.mix X K := by
    change X.cv (Many.mix (point 0) K) = _
    rw [← mix_left,cv_zero]
  rw [he] at h
  simp only [H_prod,hm,ev,FinProb.avg_add,FinProb.avg_const] at h
  simp only [gain,ev,FinProb.avg_sub]
  linarith

theorem law_fee (P : Dist G) (L : Dist F) (K : Terms F) :
    (coarse s P L).ev (fun u => cost (law s P L u) K) = fee (charge s P L) K := by
  induction K with
  | nil => exact ev_const _ _
  | cons z K ih =>
    unfold cost at *
    rw [fee]
    simp only [fee,ev,FinProb.avg_add]
    exact congrArg (_ + ·) ih

theorem bill_le (P A : Dist G) (L : Dist F) :
    bill s P L A ≤ 6*d L (s.dup A) + 8*d P A + ((coarse s P L).H-P.H) := by
  have h := Split.project (f:=s.f) (Joins.prod false (coarse s P L) (s.probe A))
  change ((coarse s P L).cv (s.probe A)).H - M (coarse s P L) (s.probe A) +
    ((coarse s P L).prod (s.probe A)).ev
      (fun z => D false (law s P L z.1) (s.post A z.2)) ≤ D false P A + D false L (s.dup A) at h
  simp only [D_false,ev_prod] at h
  unfold bill charge
  rw [ev_swap]
  have hv := d_nonneg (coarse s P L) (s.probe A)
  have h₁ := H_left' (coarse s P L) (s.probe A)
  have h₂ := H_right (coarse s P L) (s.probe A)
  unfold d at *
  have h₃ := H_left P A
  have h₄ := H_right' P A
  unfold d at h₃ h₄
  linarith only [h,hv,h₁,h₂,h₃,h₄]

theorem bill_fee (P : Dist G) (L : Dist F) (l : Terms G) :
    fee (bill s P L) l ≤ 6*cost L (applyTo s.dup l)+8*cost P l+
      l.length * ((coarse s P L).H-P.H) := by
  induction l with
  | nil => simp [fee,cost,applyTo]
  | cons z l ih =>
    rw [List.length_cons,Nat.cast_succ,fee]
    change _ ≤ 6*(d L (s.dup z.2)+cost L (applyTo s.dup l)) + 8*(d P z.2+cost P l) + _
    linarith only [ih,bill_le s P z.2 L]

end Aux

end
end Projections.Dilate.Anchor

