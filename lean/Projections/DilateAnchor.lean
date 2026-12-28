import Projections.DilateManySets

namespace Projections.Dilate.Anchor

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist Projections.Dilate.Many


/-! One central pair carries the full maximal or independent entropy charge.
The auxiliary laws are tested by independent convolution. This keeps the
splitting error independent of the dimension of the power. -/

def price (P Q : Dist G) (l : Terms G) := (cost P l + cost Q l)/2

def value (P Q : Dist G) (l : Terms G) :=
  (gain P l + gain Q l)/2 - 6*price P Q l

def basic (P Q : Dist G) (w : List ℤ) :=
  ((roll P P w).H + (roll P Q w).H)/2 - M P Q

theorem value_symm (P Q : Dist G) (l : Terms G) : value P Q l = value Q P l := by
  unfold value price
  ring

theorem replace (P Q : Dist G) (l : Terms G) :
    value P Q l + 3*price P Q l ≤
    (basic P Q (l.map Prod.fst)+basic Q P (l.map Prod.fst))/2 := by
  unfold value price gain basic M
  linarith only [Many.replace P P l,Many.replace P Q l,Many.replace Q P l,Many.replace Q Q l]

theorem price_nn (P Q : Dist G) (l : Terms G) : 0 ≤ price P Q l :=
  div_nonneg (add_nonneg (cost_nn _ _) (cost_nn _ _)) (by norm_num)

theorem roll_crude (P Q : Dist G) {w : List ℤ} {r : ℕ} (hw : fits r w) :
    (roll P Q w).H-Q.H ≤ (14+12*r)*w.length*d Q P := by
  induction w generalizing Q with
  | nil => simp [roll]
  | cons z w ih =>
    obtain ⟨ha,hr⟩ := fits_cons.mp hw
    specialize ih Q hr
    have h := crude_gain Q (l:=[(z,P)]) (r:=r) (small_cons.mpr ⟨ha,by simp [small]⟩)
    simp only [gain,cost,fee,Many.mix,add_zero] at h
    have e := H_cv_mono Q (roll P (point 0) w) (P.sc z)
    rw [← roll_left,cv_zero,cv_comm _ (P.sc _),cv_comm Q (P.sc _)] at e
    rw [roll,List.length_cons,Nat.cast_succ]
    linarith only [h,e,ih]

theorem self_d (P Q : Dist G) : d P P ≤ 3*d P Q := by
  rw [d,M]
  linarith only [double_le P Q]

theorem basic_crude (P Q : Dist G) {w : List ℤ} {r : ℕ} (hw : fits r w) :
    basic P Q w ≤ 2*(14+12*r)*w.length*d P Q := by
  have he := mul_le_mul_of_nonneg_left (self_d P Q)
    (show 0 ≤ (14+12*(r:ℝ))*w.length by positivity)
  have h := roll_crude P Q hw
  rw [d_comm Q] at h
  unfold basic M
  linarith only [h,he,roll_crude P P hw]

theorem crude (m : Bool) (P Q : Dist G) (l : Terms G) {r : ℕ} (h : small r l) :
    value P Q l ≤ 2*(14+12*r)*l.length*D m P Q := by
  have hw : fits r (l.map Prod.fst) := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    exact h z hz
  have h₁ := basic_crude P Q hw
  have h₂ := basic_crude Q P hw
  rw [List.length_map] at h₁
  rw [List.length_map,d_comm Q] at h₂
  apply le_trans _ (mul_le_mul_of_nonneg_left (d_le_D m P Q) (by positivity))
  linarith only [replace P Q l,price_nn P Q l,h₁,h₂]

def ratios (m : Bool) (k r : ℕ) : Set ℝ :=
  {x | x = 0 ∨ ∃ (G : Type) (_ : AddCommGroup G) (P Q : Dist G) (l : Terms G),
    l.length = k ∧ small r l ∧ 0 < D m P Q ∧ x = value P Q l / D m P Q}

def C (m : Bool) (k r : ℕ) := sSup (ratios m k r)

theorem bdd (m : Bool) (k r : ℕ) : BddAbove (ratios m k r) := by
  refine ⟨2*(14+12*r)*k,?_⟩
  rintro x (rfl|⟨G,i,P,Q,l,rfl,hl,h,rfl⟩)
  · positivity
  · exact (div_le_iff₀ h).mpr (crude m P Q l hl)

theorem C_spec {k r : ℕ} (m : Bool) (P Q : Dist G) {l : Terms G}
    (hk : l.length = k) (hr : small r l) :
    value P Q l ≤ C m k r * D m P Q := by
  rcases (D_nonneg m P Q).eq_or_lt with h|h
  · have ht := crude m P Q l hr
    rwa [← h,mul_zero] at ht ⊢
  exact (div_le_iff₀ h).mp (le_csSup (bdd m k r)
    (Or.inr ⟨G,inferInstance,P,Q,l,hk,hr,h,rfl⟩))

structure Strong (m : Bool) (k r : ℕ) (ε : ℝ) (P Q : Dist G) (l : Terms G) : Prop where
  len : l.length = k
  size : small r l
  pos : 0 < D m P Q
  good : (C m k r - ε) * D m P Q < value P Q l

theorem choose_pair {m : Bool} {k r : ℕ} {ε : ℝ} (he : 0 < ε) (h : ε ≤ C m k r) :
    ∃ (F : Type) (_ : AddCommGroup F) (P Q : Dist F) (l : Terms F), Strong m k r ε P Q l := by
  obtain ⟨x,hx,hx'⟩ := exists_lt_of_lt_csSup
    (show (ratios m k r).Nonempty from ⟨0,Or.inl rfl⟩)
    (show C m k r - ε < sSup (ratios m k r) from sub_lt_self _ he)
  rcases hx with rfl|⟨F,i,P,Q,l,hk,hr,hp,rfl⟩
  · linarith only [hx',h]
  · exact ⟨F,i,P,Q,l,hk,hr,hp,(lt_div_iff₀ hp).mp hx'⟩

end
end Projections.Dilate.Anchor

