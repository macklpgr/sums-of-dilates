import Projections.DilateCost
import Projections.DilateBlockNoise

namespace Projections.Dilate

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist

/-- Substituting an independent input in a single linear term. -/
theorem channel (P Q W : Dist G) (a : ℤ) :
    ((P.sc a).cv W).H ≤ ((Q.sc a).cv W).H + (P.cv (Q.sc (-1))).H - Q.H := by
  have h := relay (P.prod W) Q Prod.snd (fun x => -x.1) a
  have hp : (P.prod W).map (fun x => -x.1) = P.sc (-1) := by
    ext t
    simp only [ev_sc,ev_map,ev_prod,ev_const,neg_one_smul]
  have ht : (P.prod W).map (fun x => x.2 - a • (-x.1)) = (P.sc a).cv W := by
    ext t
    simp only [ev_cv,ev_sc,ev_map,ev_prod,smul_neg,sub_neg_eq_add,add_comm]
  have hn := ((P.sc (-1)).cv Q).H_neg
  rw [sc_cv,sc_sc,neg_mul_neg,one_mul,sc_one] at hn
  rw [hp,ht,map_snd,cv_comm W,← hn] at h
  linarith

/-- Diminishing increments along independent sums. -/
theorem Dist.H_cv_mono (P Q S : Dist G) :
    ((P.cv Q).cv S).H - (P.cv Q).H ≤ (P.cv S).H - P.H := by
  let U := (P.prod Q).prod S
  let f (x : (G × G) × G) := (x.1.1+x.1.2,x.2)
  let g (x : (G × G) × G) := (x.1.1+x.2,x.1.2)
  let t (x : (G × G) × G) := x.1.1+x.1.2+x.2
  have hf : U.map f = (P.cv Q).prod S := by
    ext u
    simp only [U, f, ev_map,ev_cv,ev_prod]
  have hg : U.map g = (P.cv S).prod Q := by
    ext u
    simp only [U, g, ev_map,ev_cv,ev_prod]
    exact P.ev_congr fun x _ => ev_swap Q S (fun y z => u (x+z,y))
  have ht : U.map t = (P.cv Q).cv S := by
    ext u
    simp only [U, t, ev_map,ev_cv,ev_prod]
  have h₁ : Factors U.raw t f := by
    intro x _ y _ h
    exact congrArg (fun z : G × G => z.1+z.2) h
  have h₂ : Factors U.raw t g := by
    intro x _ y _ h
    unfold t
    rw [add_right_comm,add_right_comm y.1.1]
    exact congrArg (fun z : G × G => z.1+z.2) h
  have hi : Function.Injective (fun x => (f x,g x)) := by
    rintro ⟨⟨x,y⟩,z⟩ ⟨⟨u,v⟩,w⟩ he
    simp only [f,g,Prod.mk.injEq] at he
    obtain ⟨⟨hx,rfl⟩,_,rfl⟩ := he
    rw [add_right_cancel hx]
  have h := ent_submod h₁ h₂
  rw [← H_map,← H_map,← H_map,← H_map,H_inj _ hi,hf,hg,ht,H_prod,H_prod] at h
  rw [show U.H = P.H + Q.H + S.H by rw [show U = (P.prod Q).prod S from rfl,
    H_prod,H_prod]] at h
  linarith

end
end Projections.Dilate

