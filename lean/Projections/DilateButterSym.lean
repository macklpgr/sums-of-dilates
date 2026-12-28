import Projections.DilateButterExtreme

/-! # A symmetric nearly optimal law -/
noncomputable section
namespace Projections.Dilate.Butter
open ExactShin Real Projections.Dilate.Dist Projections.Dilate.Split Projections.Dilate.Had
open scoped Classical
variable {G : Type} [AddCommGroup G]

lemma split_test (s : ℕ) (hs : 0 < best s) (P Q L T : Dist G) (f : G →+ G) :
    best s * d (P.cv (L.map f)) (Q.cv (T.map f)) + test s L T ≤
      best s * (d P Q + d L T) + self L + self T +
        (M (P.cv (L.map f)) (Q.cv (T.map f)) - M P Q) := by
  simpa only [D_false] using combine (m:=false) hs (test s) (test_replace s)
    (fun U V => by rw [D_false]; exact test_spec s U V) P Q L T f

lemma test_swap (s : ℕ) (P Q : Dist G) : test s Q P = test s P Q := by
  rw [test,test,M_comm,add_comm]

lemma add_opt {s : ℕ} (hs : 8 ≤ best s) {P Q : Dist G}
    (hn : (best s - 1)*d P Q < test s P Q) :
    (best s - 8)*d (P.cv Q) (P.cv Q) < test s (P.cv Q) (P.cv Q) := by
  have hu := split_test s (by linarith only [hs]) P Q Q P (AddMonoidHom.id G)
  have he (X : Dist G) : X.map (AddMonoidHom.id G) = X := map_id _
  rw [he,he,cv_comm Q P,M_self,test_swap s P Q,d_comm Q P] at hu
  have ht : test s P Q ≤ test s (P.cv Q) (P.cv Q) + d P Q := by
    have hq := h_add s (AddMonoidHom.id G) Q P
    rw [cv_comm Q P] at hq
    rw [h_repeat,test,d]
    linarith only [h_add s (AddMonoidHom.id G) P Q,hq]
  have hx := self_le Q P
  rw [d_comm] at hx
  have hy := self_le P Q
  have hd : (P.cv Q).H - M P Q ≤ d P Q := le_rfl
  rcases le_total (d P Q) (d (P.cv Q) (P.cv Q)) with hm|hm
  · linarith only [hn,hu,ht,hm,hx,hy,hd]
  have hv := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hs)
  linarith only [hn,ht,hv,d_nonneg P Q]

lemma sym_opt {s : ℕ} (hs : 24 ≤ best s) {P : Dist G}
    (hn : (best s - 8)*d P P < test s P P) :
    (best s - 24)*d (P.cv (P.sc (-1))) (P.cv (P.sc (-1))) <
      test s (P.cv (P.sc (-1))) (P.cv (P.sc (-1))) := by
  have hu := split_test s (by linarith only [hs]) P P P P (Dyad.negMul 1)
  have he : P.map (Dyad.negMul 1) = P.sc (-1) := rfl
  rw [he,M_self,M_self] at hu
  have ht : test s P P ≤ test s (P.cv (P.sc (-1))) (P.cv (P.sc (-1))) + self P := by
    rw [h_repeat,h_repeat,self]
    linarith only [h_enlarge s (AddMonoidHom.id G) P P (P.sc (-1)) (P.sc (-1))]
  have hx := self_le P P
  have hd : (P.cv (P.sc (-1))).H - P.H ≤ self P := le_rfl
  rcases le_total (d P P) (d (P.cv (P.sc (-1))) (P.cv (P.sc (-1)))) with hm|hm
  · linarith only [hn,hu,ht,hm,hx,hd]
  have hv := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hs)
  linarith only [hn,ht,hv,hx,d_nonneg P P]

theorem symmetric_near {s : ℕ} (hs : 24 ≤ best s) :
    ∃ (F : Type) (_ : AddCommGroup F) (W : Dist F),
      W.sc (-1) = W ∧ (best s - 24)*d W W < test s W W := by
  obtain ⟨F,_,P,Q,_,hh⟩ := near (s:=s) (by linarith only [hs])
  exact ⟨F,inferInstance,noise P Q,noise_neg P Q,sym_opt hs (add_opt (by linarith only [hs]) hh)⟩

end Projections.Dilate.Butter
