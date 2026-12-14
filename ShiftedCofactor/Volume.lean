module

public import ShiftedCofactor.Geometry

/-! # Uniform lower volume, including the shorter residual scale -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

variable {D A : ℝ} {q w : Quad} {o i l : Fin 4} {τ υ : Triple}

open Real
variable {η c : ℝ} {S : Finset Quad}

/-- The product of the three selected logarithmic sizes absorbs both
dyadic logarithms and the entire accounting-scale exponential. -/
theorem volume (hl : legal D A q) (hd : 1<D) (ha : 1<A) (hx : 2 < q 1)
    (he : 1 < scale (q 1)) (hw : 2 < residual q) :
    log D*log A/20*exp (account q) ≤ logSizes (root q) q := by
  have hd' := log_pos hd
  have ha' := log_pos ha
  obtain ⟨h₁,h₂,h₃,h₄⟩ := log_pair hl hx he
  obtain ⟨h₅,h₆,_⟩ := log_edges hl (by linarith) (by linarith)
  have hv : exp (account q) ≤ exp (scale (q 1)) :=
    exp_monotone (Nat.cast_le.mpr (min_le_left _ _))
  have hr : exp (account q) ≤ log (residual q) :=
    (exp_monotone (Nat.cast_le.mpr (min_le_right _ _))).trans (scale_lo hw)
  have aux (a b c u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
      (h₁ : log D ≤ a*u) (h₂ : log A ≤ b*v) (h₃ : exp (account q) ≤ c*w)
      (hh : a*b*c ≤ 20) :
      log D*log A/20*exp (account q) ≤ u*v*w := by
    have hmul := mul_le_mul (mul_le_mul h₁ h₂ ha'.le (hd'.le.trans h₁))
      h₃ (exp_pos _).le (mul_nonneg (hd'.le.trans h₁) (ha'.le.trans h₂))
    linarith [mul_le_mul_of_nonneg_right hh (mul_nonneg (mul_nonneg hu hv) hw)]
  have hu (i) := log_natCast_nonneg (q i)
  unfold root
  dsimp only
  split_ifs with h₀ h₇ h₈ h₉
  · norm_num [logSizes,walk]
    apply le_trans (aux 4 5 1 _ _ _ (hu 0) (hu 3) (hu 1)
      (by linarith) (by linarith) (by linarith) (by norm_num))
    exact le_of_eq (by ring)
  · norm_num [logSizes,walk]
    apply le_trans (aux 4 3 1 _ _ _ (hu 0) (hu 2) (hu 1)
      (by linarith) (by linarith) (by linarith) (by norm_num))
    exact le_of_eq (by ring)
  · norm_num [logSizes,walk]
    apply le_trans (aux 2 5 2 _ _ _ (hu 1) (hu 3) (hu 2)
      (by linarith) (by linarith) (by linarith) (by norm_num))
    exact le_of_eq (by ring)
  · rw [residual,max_eq_right h₉] at hr
    norm_num [logSizes,walk]
    exact aux 2 3 1 _ _ _ (hu 1) (hu 2) (hu 3)
      (by linarith) (by linarith) (by linarith) (by norm_num)
  rw [residual,max_eq_left (le_of_not_ge h₉)] at hr
  norm_num [logSizes,walk]
  apply le_trans (aux 2 3 1 _ _ _ (hu 1) (hu 2) (hu 0)
    (by linarith) (by linarith) (by linarith) (by norm_num))
  exact le_of_eq (by ring)

/-- If both residuals are small then the dyad bases have log-log sizes
within two of the exchange scale on the needed sides. -/
theorem near_dyads (hl : legal D A q) (hd : 1<D) (ha : 1<A) (hx : 2 < q 1)
    (he : 4 ≤ scale (q 1))
    (hs : scale (residual q)<scale (q 1)) :
    log (log D) ≤ scale (q 1)+2 ∧ (scale (q 1):ℝ)-2 ≤ log (log A) := by
  have hd' := log_pos hd
  have ha' := log_pos ha
  obtain ⟨h₁,h₂,h₃,h₄⟩ := log_pair hl hx (by omega)
  obtain ⟨h₅,h₆,h₇⟩ := log_edges hl (by linarith) (by linarith)
  have hu : log (residual q) < exp (scale (q 1)) := by
    by_cases hw : 1 < residual q
    · exact below_scale hw hs
    have hh : residual q=1 := le_antisymm (le_of_not_gt hw)
      ((hl.1 0).trans_le (le_max_left _ _))
    simpa only [hh,Nat.cast_one,log_one] using exp_pos ((scale (q 1)):ℝ)
  have hh := log_le_log (Nat.cast_pos.mpr (hl.1 0)) (Nat.cast_le.mpr (le_max_left (q 0) (q 3)))
  have hr : log D ≤ exp (scale (q 1))*4 := by unfold residual at hu;linarith
  have ht : exp (scale (q 1)) ≤ log A*4 := by
    have h : (4:ℝ) ≤ scale (q 1) := by exact_mod_cast he
    linarith [add_one_le_exp (scale (q 1)),log_two_lt_d9]
  have hL := log_le_log hd' hr
  have hR := log_le_log (exp_pos _) ht
  rw [log_mul (by positivity) (by norm_num),log_exp] at hL
  rw [log_exp,log_mul ha'.ne' (by norm_num)] at hR
  have h₈ : log 4 ≤ 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]
    norm_num
    linarith [log_two_lt_d9]
  constructor <;> linarith

end
end ShiftedCofactor
end
