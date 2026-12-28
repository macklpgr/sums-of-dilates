import Projections.DilateHadMatrix

/-! # Splitting one coefficient over disjoint independent noise blocks -/
noncomputable section
namespace Projections.Dilate.Had
open Projections.Dilate.Dist ExactShin
open scoped Classical
variable {G : Type} [AddCommGroup G]

def gain (N X : Dist G) := (N.cv X).H - N.H

lemma gain_add (N T P : Dist G) (a b : ℤ) :
    gain (N.cv T) (P.sc (a+b)) ≤ gain N (P.sc a) + gain T (P.sc b) := by
  let V := (N.prod T).prod P
  let x (i : (G × G) × G) := i.1.1 + a • i.2
  let y (i : (G × G) × G) := i.1.2 + b • i.2
  let z (i : (G × G) × G) := i.1.1 + i.1.2 + (a+b) • i.2
  let l (i : (G × G) × G) := (i.1.1 + i.1.2,i.2)
  let w (i) := (x i,y i)
  have hx : V.map x = N.cv (P.sc a) := by
    apply Dist.ext
    intro u
    simp only [V,x,ev_cv,ev_sc,ev_prod,ev_map,ev_const]
  have hy : V.map y = T.cv (P.sc b) := by
    apply Dist.ext
    intro u
    simp only [V,y,ev_cv,ev_sc,ev_prod,ev_map,ev_const]
  have hz : V.map z = (N.cv T).cv (P.sc (a+b)) := by
    apply Dist.ext
    intro u
    simp only [V,z,ev_cv,ev_sc,ev_prod,ev_map]
  have hl : V.map l = (N.cv T).prod P := by
    apply Dist.ext
    intro u
    simp only [V,l,ev_cv,ev_prod,ev_map]
  have hi : Function.Injective (fun i => (l i,w i)) := by
    rintro ⟨⟨m,n⟩,p⟩ ⟨⟨r,s⟩,q⟩ e
    simp only [l,w,x,y,Prod.mk.injEq] at e
    obtain ⟨⟨_,rfl⟩,he,hf⟩ := e
    simp [add_right_cancel he,add_right_cancel hf]
  have h₁ : Factors V.raw z w := by
    have h (i) : z i = (w i).1 + (w i).2 := by
      simp only [z,w,x,y,add_smul]
      abel
    intro i _ j _ e
    rw [h i,h j,e]
  have h₂ : Factors V.raw z l := by
    intro i _ j _ e
    rw [show z i = (l i).1 + (a+b) • (l i).2 from rfl,
      show z j = (l j).1 + (a+b) • (l j).2 from rfl,e]
  have ht := ent_submod h₂ h₁
  rw [← H_map,← H_map,← H_map,← H_map,hl,hz,H_inj _ hi,H_prod] at ht
  have hu : (V.map w).H ≤ (N.cv (P.sc a)).H + (T.cv (P.sc b)).H := by
    rw [←hx,←hy]
    exact Dist.subadd V x y
  have hh : V.H = N.H + T.H + P.H := by unfold V; rw [H_prod,H_prod]
  unfold gain
  linarith only [ht,hu,hh]

lemma gain_extra (N T P : Dist G) : gain (N.cv T) P ≤ gain N P := by
  have h := gain_add N T P 1 0
  rw [add_zero,sc_one,sc_zero] at h
  simpa only [gain,cv_zero,sub_self,add_zero] using h

end Projections.Dilate.Had
