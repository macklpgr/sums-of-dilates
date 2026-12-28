import Projections.DilateManyCopies

namespace Projections.Dilate.Many

open ExactShin Real Finset
open scoped Classical
noncomputable section

variable {α β γ : Type} {G F : Type} [AddCommGroup G] [AddCommGroup F]

open Projections.Dilate.Dist


/-- The independent weighted sum with a free background law B. -/
def roll (P B : Dist G) : List ℤ → Dist G
  | [] => B
  | a::w => (P.sc a).cv (roll P B w)

def fits (r : ℕ) (w : List ℤ) : Prop := ∀ a ∈ w, a.natAbs < 2^r

theorem fits_cons {a : ℤ} {w : List ℤ} {r : ℕ} :
    fits r (a::w) ↔ a.natAbs < 2^r ∧ fits r w := by simp [fits]

theorem replace (Q B : Dist G) (l : Terms G) :
    (mix B l).H ≤ (roll Q B (l.map Prod.fst)).H + 3 * cost Q l := by
  induction l generalizing B with
  | nil => simp [mix,roll,cost,fee]
  | cons z l ih =>
    have hh := ih ((Q.sc z.1).cv B)
    have h := channel z.2 Q (mix B l) z.1
    rw [mix_left] at hh
    have hg (C : Dist G) (w : List ℤ) :
        roll Q (C.cv B) w = C.cv (roll Q B w) := by
      induction w with
      | nil => rfl
      | cons a w ht => rw [roll,roll,ht,cv_left_comm]
    rw [hg] at hh
    rw [mix,List.map_cons,roll]
    change _ ≤ _ + 3 * (d Q z.2 + cost Q l)
    have hm := mixed_le z.2 Q
    rw [d_comm z.2,M_comm z.2] at hm
    linarith only [hm,h,hh,H_left' Q z.2]

theorem roll_left (Q B A : Dist G) (w : List ℤ) :
    roll Q (A.cv B) w = A.cv (roll Q B w) := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [roll,roll,ih,cv_left_comm]

theorem digit_pair (P N : Dist G) {r : ℕ} {w : List ℤ} (hw : fits (r+1) w) :
    ∃ (e a : List ℤ) (W : Dist (G × G)),
       e.length = w.length ∧ a.length = w.length ∧ fits 1 e ∧ fits r a ∧
       W.map Prod.fst = roll P N e ∧ W.map Prod.snd = roll P (point 0) a ∧
       W.map (fun z => z.1 - (-2:ℤ) • z.2) = roll P N w := by
  induction w with
  | nil =>
    refine ⟨[],[],N.prod (point 0),rfl,rfl,by simp [fits],by simp [fits],
      map_fst _ _,map_snd _ _,?_⟩
    ext t
    simp [roll,ev_prod,ev_point,ev_map]
  | cons z w ih =>
    obtain ⟨hz,ht⟩ := fits_cons.mp hw
    obtain ⟨e,a,W,he,ha,h₁,h₂,hf,hs,hw'⟩ := ih ht
    obtain ⟨x,y,hx,hy,ez⟩ := split_digit (by decide : 1 ≤ 2) hz
    let V := (P.prod W).map (fun t => (x • t.1+t.2.1,y • t.1+t.2.2))
    refine ⟨x::e,y::a,V,by simp [he],by simp [ha],fits_cons.mpr ⟨hx,h₁⟩,
      fits_cons.mpr ⟨hy,h₂⟩,?_,?_,?_⟩
    · rw [roll,← hf]
      ext t
      simp only [V,ev_cv,ev_prod,ev_sc,ev_map]
    · rw [roll,← hs]
      ext t
      simp only [V,ev_cv,ev_prod,ev_sc,ev_map]
    · rw [roll,← hw',ez]
      ext t
      simp only [V,ev_cv,ev_prod,ev_sc,ev_map]
      apply ev_congr
      intro u _
      apply ev_congr
      intro v _
      congr 1
      push_cast
      rw [add_zsmul,mul_zsmul,neg_smul,neg_smul,sub_neg_eq_add,sub_neg_eq_add,smul_add]
      abel

end
end Projections.Dilate.Many

