import Projections.DilateBase

namespace Projections.Dilate.Dist

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

theorem ev_indic (P : Dist α) (a : α) :
    P.ev (fun x => if x = a then 1 else 0) = P.raw.w a := by
  by_cases h : a ∈ P.raw.supp
  · simp [ev, FinProb.avg, h]
  · simp [ev, FinProb.avg, h, P.raw.outside a h]

theorem mem (P : Dist α) {x : α} : x ∈ P.raw.supp ↔ 0 < P.raw.w x :=
  ⟨P.pos x, fun h => by_contra fun hn => h.ne' (P.raw.outside x hn)⟩

@[ext] theorem ext {P Q : Dist α} (h : ∀ t, P.ev t = Q.ev t) : P = Q := by
  have hw : P.raw.w = Q.raw.w := by
    funext a
    rw [← ev_indic, ← ev_indic Q, h]
  have hs : P.raw.supp = Q.raw.supp := by
    exact Finset.ext fun x => by rw [mem,mem,hw]
  cases P with
  | mk p hp =>
    cases Q with
    | mk q hq =>
      change p.w = q.w at hw
      change p.supp = q.supp at hs
      cases p; cases q
      cases hs; cases hw
      rfl

theorem ev_map (P : Dist α) (f : α → β) (t : β → ℝ) :
    (P.map f).ev t = P.ev (fun x => t (f x)) := P.raw.group f t

theorem ev_point (x : α) (t : α → ℝ) : (point x).ev t = t x := by
  simp [point, ev, FinProb.avg]

theorem ev_prod (P : Dist α) (Q : Dist β) (t : α × β → ℝ) :
    (P.prod Q).ev t = P.ev (fun x => Q.ev (fun y => t (x,y))) := by
  simp [ev, prod, FinProb.avg, sum_product, mul_sum, mul_assoc]

theorem ev_joint (P : Dist α) (K : α → Dist β) (t : α × β → ℝ) :
    (P.joint K).ev t = P.ev (fun x => (K x).ev (fun y => t (x,y))) := by
  unfold ev FinProb.avg
  dsimp only [joint]
  rw [sum_image (fun ⟨a,b⟩ _ ⟨c,d⟩ _ h => by simp at h; simp [h]), sum_sigma]
  simp only [mul_sum, mul_assoc]

theorem ev_bind (P : Dist α) (K : α → Dist β) (t : β → ℝ) :
    (P.bind K).ev t = P.ev (fun x => (K x).ev t) := by
  rw [bind, ev_map, ev_joint]

theorem ev_swap (P : Dist α) (Q : Dist β) (t : α → β → ℝ) :
    P.ev (fun x => Q.ev (t x)) = Q.ev (fun y => P.ev (fun x => t x y)) := by
  simp only [ev, FinProb.avg, mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

theorem ev_const (P : Dist α) (c : ℝ) : P.ev (fun _ => c) = c := P.raw.avg_const c
theorem ev_mono (P : Dist α) {f g : α → ℝ}
    (h : ∀ x ∈ P.raw.supp, f x ≤ g x) : P.ev f ≤ P.ev g :=
  P.raw.avg_mono fun x hx _ => h x hx

theorem ev_congr (P : Dist α) {f g : α → ℝ}
    (h : ∀ x ∈ P.raw.supp, f x = g x) : P.ev f = P.ev g := P.raw.avg_congr h

theorem mem_map {P : Dist α} {f : α → β} {y : β} :
    y ∈ (P.map f).raw.supp ↔ ∃ x ∈ P.raw.supp, f x = y := mem_image

theorem mem_prod {P : Dist α} {Q : Dist β} {x : α × β} :
    x ∈ (P.prod Q).raw.supp ↔ x.1 ∈ P.raw.supp ∧ x.2 ∈ Q.raw.supp := mem_product

theorem mem_joint {P : Dist α} {K : α → Dist β} {x : α × β} :
    x ∈ (P.joint K).raw.supp ↔ x.1 ∈ P.raw.supp ∧ x.2 ∈ (K x.1).raw.supp := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hz,rfl⟩ := mem_image.mp h
    exact mem_sigma.mp hz
  · intro h
    exact mem_image.mpr ⟨⟨x.1,x.2⟩, mem_sigma.mpr h, rfl⟩

theorem map_map (P : Dist α) (f : α → β) (g : β → γ) :
    (P.map f).map g = P.map (fun x => g (f x)) := by
  ext t
  rw [ev_map, ev_map, ev_map]

theorem map_id (P : Dist α) : P.map id = P := by
  ext t
  rw [ev_map]
  rfl

theorem map_point (x : α) (f : α → β) : (point x).map f = point (f x) := by
  ext t
  rw [ev_map, ev_point, ev_point]

theorem map_fst (P : Dist α) (Q : Dist β) : (P.prod Q).map Prod.fst = P := by
  ext t
  simp only [ev_map, ev_prod, ev_const]

theorem map_snd (P : Dist α) (Q : Dist β) : (P.prod Q).map Prod.snd = Q := by
  ext t
  simp only [ev_map, ev_prod, ev_const]

theorem H_map (P : Dist α) (f : α → β) : (P.map f).H = ent P.raw f :=
  ent_eq_of_same_law (P := (P.map f).raw) (f := id) (Q := P.raw) (l := f) (P.ev_map f)

theorem H_ev (P : Dist α) : P.H = P.ev (fun x => -log (P.raw.w x)) := by
  rw [H, ent_avg]
  apply P.ev_congr
  intro x _
  rw [P.raw.push_indicator]
  exact congrArg (fun y => -log y) (P.ev_indic x)

theorem H_nonneg (P : Dist α) : 0 ≤ P.H := ent_nonneg _ _

theorem H_map_le (P : Dist α) (f : α → β) : (P.map f).H ≤ P.H := by
  rw [H_map]
  apply ent_le_of_factor (g := id)
  exact fun _ _ _ _ e => congrArg f e

theorem H_point (x : α) : (point x).H = 0 := by
  rw [H_ev, ev_point]
  simp [point]

theorem H_joint (P : Dist α) (K : α → Dist β) :
    (P.joint K).H = P.H + P.ev (fun x => (K x).H) := by
  rw [H_ev, ev_joint, H_ev, ← P.raw.avg_add]
  apply P.ev_congr
  intro x hx
  rw [H_ev, ← (K x).ev_const (-log _), ← (K x).raw.avg_add]
  apply (K x).ev_congr
  intro y hy
  change -log (P.raw.w x * (K x).raw.w y) = _
  rw [log_mul (P.pos _ hx).ne' ((K x).pos _ hy).ne', neg_add]

theorem H_prod (P : Dist α) (Q : Dist β) : (P.prod Q).H = P.H + Q.H := by
  have h : P.prod Q = P.joint (fun _ => Q) := by
    ext t
    rw [ev_prod, ev_joint]
  rw [h, H_joint, ev_const]

end
end Projections.Dilate.Dist

