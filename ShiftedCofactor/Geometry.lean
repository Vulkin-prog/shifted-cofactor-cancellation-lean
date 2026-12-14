module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Price

/-! # The three independent logarithmic sizes of an exchange -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

variable {D A : ℝ} {q w : Quad} {o i l : Fin 4} {τ υ : Triple}

open Real
variable {η c : ℝ} {S : Finset Quad}

theorem scale_lo (hx : 2 < x) : exp (scale x) ≤ log x := by
  have hx' : (3:ℝ) ≤ x := by exact_mod_cast hx
  have h : 1 ≤ log (x:ℝ) := (le_log_iff_exp_le (by linarith)).mpr
    (by linarith [exp_one_lt_d9])
  exact (exp_le_exp.mpr (Nat.floor_le (log_nonneg h))).trans_eq (exp_log (by linarith))

theorem scale_ge (hx : 1 < x) (he : exp (h:ℝ) ≤ log x) : h ≤ scale x :=
  Nat.le_floor ((le_log_iff_exp_le (log_pos (by exact_mod_cast hx))).mpr he)

theorem below_scale (hx : 1 < x) (h : scale x < j) : log x < exp (j:ℝ) := by
  rw [← log_lt_iff_lt_exp (log_pos (by exact_mod_cast hx))]
  exact (Nat.lt_floor_add_one _).trans_le (by unfold scale at h;exact_mod_cast h)

theorem scale_hi (hx : 1 < x) : log x < exp ((scale x:ℝ)+1) := by
  simpa only [Nat.cast_succ] using below_scale hx (Nat.lt_succ_self _)

theorem scale_upper (hx : 1 < x) (hy : y ≤ 2*x) : y ≤ ceilingAt (scale x) := by
  have hp : (0:ℝ)<x := by exact_mod_cast Nat.zero_lt_of_lt hx
  have he := (log_lt_iff_lt_exp hp).mp (scale_hi hx)
  exact Nat.le_floor (le_trans (show (y:ℝ) ≤ 2*x by exact_mod_cast hy)
    (mul_le_mul_of_nonneg_left he.le (by norm_num)))

theorem log_pair (hl : legal D A q) (hx : 2 < q 1) (he : 1 < scale (q 1)) :
    exp (scale (q 1)) ≤ log (q 1) ∧ log (q 1) ≤ 3 * exp (scale (q 1)) ∧
    exp (scale (q 1)) ≤ 2 * log (q 2) ∧ log (q 2) ≤ 4 * exp (scale (q 1)) := by
  have h₁ : (0:ℝ) < q 1 := by exact_mod_cast hl.1 1
  have h₂ : (0:ℝ) < q 2 := by exact_mod_cast hl.1 2
  have h₃ := log_le_log h₁ (show (q 1:ℝ)≤2*q 2 by exact_mod_cast hl.2.2.2.1.le)
  have h₄ := log_le_log h₂ (show (q 2:ℝ)≤2*q 1 by exact_mod_cast hl.2.2.2.2.le)
  rw [log_mul (by norm_num) h₂.ne'] at h₃
  rw [log_mul (by norm_num) h₁.ne'] at h₄
  have h₅ := scale_hi (show 1 < q 1 by omega)
  rw [exp_add] at h₅
  have h₆ : (2:ℝ) ≤ scale (q 1) := by exact_mod_cast he
  have h₇ := add_one_le_exp (scale (q 1))
  have h₈ := mul_le_mul_of_nonneg_left (show exp 1≤3 by linarith [exp_one_lt_d9])
    (exp_pos (scale (q 1))).le
  exact ⟨scale_lo hx,by linarith,by linarith [scale_lo hx,log_two_lt_d9],by linarith [log_two_lt_d9]⟩

theorem log_edges (hl : legal D A q) (hd : 0<D) (ha : 0<A) :
    log D ≤ log (q 0)+log (q 1) ∧ log A ≤ log (q 2)+log (q 3) ∧
    log (q 2) ≤ log 2+log A := by
  have hp (i) : (q i:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hl.1 i).ne'
  have h₁ := log_le_log hd hl.2.1.1.le
  have h₂ := log_le_log ha hl.2.2.1.1.le
  have h₃ : q 2 ≤ rightProd q := Nat.le_mul_of_pos_right _ (hl.1 3)
  have hh := log_le_log (Nat.cast_pos.mpr (hl.1 2)) ((Nat.cast_le.mpr h₃).trans hl.2.2.1.2)
  rw [leftProd,Nat.cast_mul,log_mul (hp _) (hp _)] at h₁
  rw [rightProd,Nat.cast_mul,log_mul (hp _) (hp _)] at h₂
  rw [log_mul (by norm_num) ha.ne'] at hh
  exact ⟨h₁,h₂,hh⟩

end
end ShiftedCofactor
end
