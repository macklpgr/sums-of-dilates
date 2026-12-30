import Projections.DilateAnchorSharp
import Projections.DilateBlockShare

/-! Scaling the symmetric noise. The maximal and independent normalizations
use different sequences of laws, but the same estimate on their increments. -/

namespace Projections.Dilate.Anchor

open Projections.Dilate.Dist Projections.Dilate.Many
noncomputable section

variable {G : Type} [AddCommGroup G]
variable {m : Bool} {k r : ℕ} {ε : ℝ} {P Q : Dist G} {l : Terms G}

/-- Both rows have the law of a multiple of a sum of noise terms. -/
private theorem scaledRows (m : Bool) (P Q : Dist G) (l : Terms G)
    (b : ℕ) (hb : 0 < b) (a : ℤ) :
    let R := (Z P Q b).sc a
    Nonempty (Rows m P Q l (4*b) R R) := by
  obtain ⟨p⟩ := pair m P Q l a
  obtain ⟨q⟩ := pair m P Q l (a * (-1))
  have hc : Nonempty (Rows m P Q l 4 ((noise P Q).sc a) ((noise P Q).sc a)) := by
    rw [noise,sc_cv,sc_sc]
    exact ⟨p.join q⟩
  dsimp only
  induction b,hb using Nat.le_induction with
  | base => rw [Z,rep_one]; exact hc
  | succ b _ ih =>
    rw [Nat.mul_succ,Z,rep_succ,sc_cv]
    exact ⟨ih.some.join hc.some⟩

/-- Append a scaled row to the pivot construction before conditioning. -/
private theorem Strong.scaled_bound (h : Strong m k r ε P Q l)
    (hk : 0 < k) (he : 0 < ε) (hc : 0 < C m k r) {b : ℕ} (hb : 0 < b)
    (ht : 8*b*ε ≤ 1) (a : ℤ) :
    let N := Z P Q b
    let R := N.cv (N.sc a)
    C m k r * D m R R ≤ (C m k r + 36*k)*D m P Q + k*(R.H - M P Q) := by
  obtain ⟨n,U,V,t,hn,hu,hv⟩ := seed m P Q l b hb
  obtain ⟨w⟩ := scaledRows m P Q l b hb a
  let z := t.join w
  let N := Z P Q b
  let R := N.cv (N.sc a)
  have ha : Aux.coarse z.s P z.L = R := by rw [Aux.coarse,z.fst,← cv_assoc,hu]
  have hz : Aux.coarse z.s Q z.T = R := by rw [Aux.coarse,z.snd,← cv_assoc,hv]
  have hn' : ((n+4*b:ℕ):ℝ) + 1 = 8*b := by
    exact_mod_cast (show n+4*b+1 = 8*b by omega)
  have hε : ((n+4*b:ℕ):ℝ)*ε + ε ≤ 1 := by
    linarith only [ht,congrArg (· * ε) hn']
  have hε' : ε ≤ 1 := by
    linarith only [hε, mul_nonneg (Nat.cast_nonneg (n+4*b) : (0:ℝ) ≤ _) he.le]
  change C m k r * D m R R ≤ (C m k r + 36*k)*D m P Q + k*(R.H - M P Q)
  rw [← le_div_iff₀' hc]
  apply D_le
  intro W hW
  have hw : Joins m (Aux.coarse z.s P z.L) (Aux.coarse z.s Q z.T) W := by rwa [ha,hz]
  have hi := Aux.split z.s hc.le hw h.size h.len
  rw [ha,hz,z.num] at hi
  rw [le_div_iff₀' hc]
  have hd := mul_le_mul_of_nonneg_left z.den hc.le
  have hg := mul_le_mul_of_nonneg_left h.good.le (Nat.cast_nonneg (n+4*b) : (0:ℝ) ≤ _)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hs := mul_le_mul_of_nonneg_right (show ((n+4*b:ℕ):ℝ)*ε ≤ k by linarith) h.pos.le
  have h₀ := mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ _) h.pos.le
  rw [show M R R = R.H by unfold M; ring] at hi ⊢
  linarith only [hi,hd,hg,hs,h₀,h.price_le hε' hk]

/-- Bound each successive increment by the same geometric envelope. -/
private theorem scale_sum {c u B : ℝ} (hc : 0 < c) (hu : 0 ≤ u) (hb : 0 ≤ B)
    (f : ℕ → ℝ) (t : ℕ)
    (h : ∀ i ≤ t, c*(f (i+1)-f i) ≤ c*B + u*(f i-f 0)) :
    f (t+1)-f 0 ≤ (t+1)*(B*(1+u/c)^t) := by
  have h₁ : 1 ≤ 1+u/c := le_add_of_nonneg_right (div_nonneg hu hc.le)
  have env (i : ℕ) (hi : i ≤ t) :
      c*B + u*(f i-f 0) ≤ c*(B*(1+u/c)^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h₀ := Nat.le_of_succ_le hi
      specialize ih h₀
      have hi' := le_of_mul_le_mul_left ((h i h₀).trans ih) hc
      have eq : c*(B*(1+u/c)^(i+1)) =
          c*(B*(1+u/c)^i)+u*(B*(1+u/c)^i) := by
        rw [pow_succ]
        field_simp
      rw [eq]
      linarith only [ih,mul_le_mul_of_nonneg_left hi' hu]
  have sum (i : ℕ) (hi : i ≤ t+1) : f i-f 0 ≤ i*(B*(1+u/c)^t) := by
    induction i with
    | zero => simp
    | succ i ih =>
      specialize ih (Nat.le_of_succ_le hi)
      have hi' := Nat.le_of_succ_le_succ hi
      have hn := (le_of_mul_le_mul_left ((h i hi').trans (env i hi')) hc).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ hi') hb)
      rw [Nat.cast_succ]
      linarith only [hn,ih]
  simpa only [Nat.cast_succ] using sum (t+1) le_rfl

private theorem share_step (N : Dist G) (i : ℕ) :
    let W := N.cv (N.sc (-(2:ℤ)^i))
    (N.cv (N.sc (-(2:ℤ)^(i+1)))).H - W.H ≤ D true W W := by
  have h := (H_cv_left (((N.sc (-(2:ℤ)^i)).sc 2).cv N) N).trans
    (Block.share (N.sc (-(2:ℤ)^i)) N)
  rw [sc_sc, mul_neg, ← pow_succ', cv_comm _ N, cv_comm _ N] at h
  dsimp only
  linarith only [h]

/-- Step 2 of the multiscale argument. With maximal coupling, share the
dilated component. In the independent case, apply the Hadamard inequality
and bound the entropy of 2^t+1 copies by that of 2^(t+1) copies. -/
theorem Strong.scaling (h : Strong m k r ε P Q l) (hk : 0 < k) (he : 0 < ε)
    (hc : 0 < C m k r) (j t : ℕ) (ht : 8*(2:ℝ)^(j+t)*ε ≤ 1) {B : ℝ} (hb : 0 ≤ B)
    (hstart : D m (Z P Q (2^j)) (Z P Q (2^j)) ≤ B)
    (hbase : (C m k r +36*k)*D m P Q + k*((Z P Q (2^j)).H - M P Q) ≤ C m k r * B) :
    let N := Z P Q (2^j)
    (N.cv (N.sc (-(2:ℤ)^t))).H - N.H ≤ coeff m*(t+1)*(B*(1+(k:ℝ)/C m k r)^t) := by
  let N := Z P Q (2^j)
  have ht' (i : ℕ) (hi : i ≤ j+t) : 8*(2:ℝ)^i*ε ≤ 1 := by
    refine le_trans ?_ ht
    gcongr
    norm_num
  have base : (N.cv N).H - N.H ≤ B := by
    have hh := (d_le_D m N N).trans hstart
    unfold d M at hh
    linarith only [hh]
  have incr (R : Dist G) (y : ℝ) (hy : y-R.H ≤ D m R R)
      (hr : C m k r * D m R R ≤ (C m k r + 36*k)*D m P Q + k*(R.H - M P Q)) :
      C m k r * (y-R.H) ≤ C m k r * B + k*(R.H-N.H) := by
    change (C m k r +36*k)*D m P Q + k*(N.H - M P Q) ≤ C m k r * B at hbase
    linarith only [mul_le_mul_of_nonneg_left hy hc.le,hr,hbase]
  cases m with
  | true =>
    let W : ℕ → Dist G
      | 0 => N
      | i+1 => N.cv (N.sc (-(2:ℤ)^i))
    rw [coeff,if_pos rfl,one_mul]
    apply scale_sum hc (Nat.cast_nonneg k) hb (fun i => (W i).H) t
    intro i hi
    cases i with
    | zero =>
      change C true k r * ((N.cv (N.sc (-(2:ℤ)^0))).H - N.H) ≤
        C true k r * B + k*(N.H-N.H)
      have hn : N.sc (-1) = N := Z_neg _ _ _
      rw [pow_zero,hn,sub_self,mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_left base hc.le
    | succ i =>
      exact incr (W (i+1)) (W (i+2)).H (share_step N i)
        (h.scaled_bound hk he hc (by positivity : 0 < 2^j)
          (by push_cast; exact ht' j (by omega)) (-(2:ℤ)^i))
  | false =>
    let W (i : ℕ) := Z P Q (2^(j+i))
    have step (i : ℕ) (hi : i ≤ t) :
        C false k r * ((W (i+1)).H - (W i).H) ≤ C false k r * B + k*((W i).H-(W 0).H) := by
      apply incr (W i)
      · have hh := d_le_D false (W i) (W i)
        have hw : W (i+1) = (W i).cv (W i) := by
          unfold W
          rw [← Nat.add_assoc,pow_succ',two_mul,Z_add]
        rw [hw]
        unfold d M at hh
        linarith only [hh]
      · apply h.bound hk he hc (by positivity)
        push_cast
        exact le_trans (by gcongr; norm_num) (ht' (j+i) (by omega))
    have hs := scale_sum hc (Nat.cast_nonneg k) hb (fun i => (W i).H) t step
    have hz : (N.rep (2^t+1)).H ≤ (W (t+1)).H := by
      unfold W N
      rw [Z_rep,pow_add,mul_comm (2^j)]
      apply Z_mono
      apply Nat.mul_le_mul_right
      rw [pow_succ]
      have hp : 0 < (2:ℕ)^t := by positivity
      omega
    have hh := hadamard N (Z_neg _ _ _) t
    rw [coeff,if_neg (by decide)]
    dsimp only
    change (W (t+1)).H - N.H ≤ _ at hs
    linarith only [hs,hz,hh]

end
end Projections.Dilate.Anchor
