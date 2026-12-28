import Projections.DilateGibbsPosterior

/-! # Fourier transference for an arbitrary adjoint pair -/

noncomputable section
open Finset Real
namespace Projections.Dilate.Gibbs
open Projections.Dilate.Dist ExactShin
open scoped Classical

variable {α G : Type} [AddCommGroup G]


namespace Pairing
variable {T H L : Type} [AddCommGroup T] [AddCommGroup H] [AddCommGroup L]
variable (B : Pairing G T) (C : Pairing H L) (F : G → H) (D : L → T)

variable {B C F D} [Fintype L]

lemma Adjoint.pressure (h : B.Adjoint C F D) (X : Dist G) (Y : Dist H) (c : T)
    (S : Dist L) (hs : ∀ t ∈ S.raw.supp, 0 < B.spec X (c-D t) ∧ 0 < C.spec Y t) :
    S.H ≤ log (mass (C.spec ((X.map F).cv Y))) + S.ev
      (fun t => potential (B.spec X) (c-D t)+potential (C.spec Y) t) := by
  let u := fun t => B.spec X (D t-c)*C.spec Y t
  have hn : ∀ t, 0 ≤ u t :=
    fun t => mul_nonneg ((B.admissible X).nonneg _) ((C.admissible Y).nonneg _)
  have he (t : L) : u t = B.spec X (c-D t)*C.spec Y t := by
    unfold u
    rw [← B.spec_neg X (D t-c),neg_sub]
  have hp : ∀ t ∈ S.raw.supp, 0 < u t := fun t ht =>
    (he t).symm ▸ mul_pos (hs t ht).1 (hs t ht).2
  obtain ⟨x,hx,_⟩ := ev_min S (fun _ => 0)
  have hu : 0 < ∑ t, u t := sum_pos' (fun t _ => hn t) ⟨x,mem_univ _,hp x hx⟩
  apply (variational S hn hp hu).trans
  apply add_le_add (log_le_log hu (h.shift_le X Y c))
  apply le_of_eq
  apply S.ev_congr
  intro t ht
  rw [he,log_mul (hs t ht).1.ne' (hs t ht).2.ne',neg_add]
  rfl

theorem Adjoint.transfer (h : B.Adjoint C F D) (X : Dist G) (Y : Dist H)
    (Q : Dist T) (R : Dist L)
    (hq : ∀ x ∈ Q.raw.supp, 0 < B.spec X x)
    (hr : ∀ y ∈ R.raw.supp, 0 < C.spec Y y) :
    -log (collision ((X.map F).cv Y)) ≤ log (Fintype.card L) - R.H +
      (((R.map D).cv Q).H - Q.H) + Q.ev (potential (B.spec X)) + R.ev (potential (C.spec Y)) := by
  have he := posterior_H_bound D Q R (potential (B.spec X)) (potential (C.spec Y))
    (log (mass (C.spec ((X.map F).cv Y)))) (by
      intro c hc
      apply h.pressure
      intro t ht
      obtain ⟨hm,hn⟩ := posterior_mem D Q R hc ht
      exact ⟨hq _ hm,hr _ hn⟩)
  rw [C.log_mass] at he
  linarith only [he]

end Pairing

end Projections.Dilate.Gibbs
