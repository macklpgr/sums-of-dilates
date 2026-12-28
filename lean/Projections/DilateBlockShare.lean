import Projections.DilateCost
import Projections.DilateBlockDigits

/-! # Coupling the dilated part of a block and sharing its digit inputs -/

namespace Projections.Dilate.Block

open Projections.Dilate.Dist

variable {G : Type} [AddCommGroup G]

/-- Share T exactly, and take independent copies of N. -/
theorem share (T N : Dist G) :
    (((T.sc 2).cv N).cv N).H ≤ (T.cv N).H + D true (T.cv N) (T.cv N) := by
  let V := (T.prod (N.prod N)).map
    (fun x => (x.1 + x.2.1, x.1 + x.2.2))
  have h : Joins true (T.cv N) (T.cv N) V := by
    constructor
    · apply Dist.ext
      intro φ
      simp only [V,ev_map,ev_prod,ev_const,ev_cv]
    · apply Dist.ext
      intro φ
      simp only [V,ev_map,ev_prod,ev_const,ev_cv]
    · simp
  have he : V.out = ((T.sc 2).cv N).cv N := by
    apply Dist.ext
    intro φ
    simp only [V,Dist.out,ev_map,ev_prod,ev_cv,ev_sc]
    congr 1
    funext x
    congr 1
    funext y
    congr 1
    funext z
    congr 1
    rw [two_zsmul]
    abel
  have hD := le_D h
  rw [he,M] at hD
  linarith only [hD]

noncomputable section

/-- The prefix observation at scale t. N is used independently in the two terms.
Each signed prefix coefficient is applied to a copy of the same law L. -/
def prefixLaw (N L : Dist G) (t e f : ℤ) :=
  (((N.sc t).cv (L.sc e)).cv (L.sc f)).cv N

/-- Both prefixes are doubled and then receive one signed digit each.
The first term on the right uses a maximal coupling of the current observation.
The last term pays for the digits against the independent noise reserve. -/
theorem transition (N L : Dist G) (t e f u v : ℤ) :
    (prefixLaw N L (2*t) (u+2*e) (v+2*f)).H + N.H ≤
      (prefixLaw N L t e f).H + D true (prefixLaw N L t e f) (prefixLaw N L t e f) +
        (((L.sc (-u)).cv (L.sc (-v))).cv N).H := by
  let W := ((N.prod L).prod L).prod N
  let x (i : ((G × G) × G) × G) :=
    (2:ℤ) • (t • i.1.1.1 + e • i.1.1.2 + f • i.1.2) + i.2
  let y (i : ((G × G) × G) × G) := (-u) • i.1.1.2 + (-v) • i.1.2
  let T := ((N.sc t).cv (L.sc e)).cv (L.sc f)
  have hx : W.map x = (T.sc 2).cv N := by
    apply Dist.ext
    intro φ
    simp only [W,x,T,ev_map,ev_prod,ev_cv,ev_sc]
  have hy : W.map y = (L.sc (-u)).cv (L.sc (-v)) := by
    apply Dist.ext
    intro φ
    simp only [W,y,ev_map,ev_prod,ev_cv,ev_sc,ev_const]
  have hxy : W.map (fun i => x i - (1:ℤ) • y i) =
      prefixLaw N L (2*t) (u+2*e) (v+2*f) := by
    apply Dist.ext
    intro φ
    simp only [prefixLaw,W,x,y,ev_map,ev_prod,ev_cv,ev_sc]
    congr 1
    funext a
    congr 1
    funext b
    congr 1
    funext c
    congr 1
    funext d
    congr 1
    simp only [one_smul, neg_smul, add_zsmul,mul_zsmul,smul_add]
    abel
  have h := relay W N x y 1
  rw [hxy,hx,hy,sc_one] at h
  exact le_trans h (add_le_add_left (share T N) _)

end

end Projections.Dilate.Block
