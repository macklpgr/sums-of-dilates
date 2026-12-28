import Projections.DilateBlockNoise

/-! # A single digit step by cancellation of one independent noise -/

namespace Projections.Dilate

open Projections.Dilate.Dist

variable {G : Type} [AddCommGroup G]

theorem block_step (P Q N : Dist G) (e f a b B : ℤ) :
    ((N.cv (P.sc (e+B*a))).cv (Q.sc (f+B*b))).H + N.H ≤
      (((N.cv (P.sc e)).cv (Q.sc f)).cv (N.sc (-B))).H +
      (((P.sc a).cv (Q.sc b)).cv N).H := by
  let W := N.prod (P.prod Q)
  let x (s t : ℤ) (i : G × G × G) := i.1 + s • i.2.1 + t • i.2.2
  let y (i : G × G × G) := a • i.2.1 + b • i.2.2
  have hx (s t : ℤ) : W.map (x s t) = (N.cv (P.sc s)).cv (Q.sc t) := by
    apply Dist.ext
    intro φ
    simp only [W,x,cv,sc,ev_map,ev_prod]
  have hy : W.map y = (P.sc a).cv (Q.sc b) := by
    apply Dist.ext
    intro φ
    simp only [W,y,cv,sc,ev_map,ev_prod,ev_const]
  have hxy : (fun i => x e f i - (-B) • y i) = x (e+B*a) (f+B*b) := by
    funext i
    dsimp only [x,y]
    rw [neg_smul, sub_neg_eq_add, smul_add, add_zsmul, add_zsmul, mul_zsmul, mul_zsmul]
    abel
  have h := relay W N (x e f) y (-B)
  rw [hxy,hx,hx,hy] at h
  exact h

end Projections.Dilate
