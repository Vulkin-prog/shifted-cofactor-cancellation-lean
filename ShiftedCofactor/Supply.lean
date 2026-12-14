module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Packets

/-! # Lower bound by adjoining one large prime -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

/-- Induction at all offsets avoids estimating the mass cut away near
the upper endpoint. -/
theorem wedge_lower (hp : ∀ p ∈ P,Nat.Prime p) (hm : 0<harmonicMass P)
    (hn : 0<n) (hb : B≤log n) :
    coefficient (harmonicMass P) k*(B-k*((∑ p ∈ P,weight p)/harmonicMass P)) ≤
    ∑ m ∈ packet n k, wedge B m := by
  induction k generalizing B with
  | zero =>
    have he : 1 ∈ packet n 0 :=
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨zero_lt_one,hn⟩,by simp [order]⟩
    apply le_trans _ (single_le_sum (fun i _ => wedge_nn B i) he)
    simp [coefficient_zero,wedge]
  | succ k ih =>
    let L := harmonicMass P
    let U := ∑ p ∈ P, weight p
    let C := coefficient L k
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<k+1 by positivity)
    apply le_trans _ (wedge_step hp hn hb)
    have hi (p) (_ : p ∈ P) := mul_le_mul_of_nonneg_left
      (ih (B:=B-log p) (by linarith [log_natCast_nonneg p])) (show (0:ℝ) ≤ 1/p by positivity)
    apply le_trans _ (sum_le_sum hi)
    rw [← mul_assoc,coefficient_step,Nat.cast_succ]
    have he (p : ℕ) : 1/(p:ℝ)*(C*(B-log p-k*(U/L))) =
        1/(p:ℝ)*(C*(B-k*(U/L)))-weight p*C := by unfold weight;ring
    change L*C*(B-(k+1:ℝ)*(U/L)) ≤ ∑ p ∈ P, 1/(p:ℝ)*(C*(B-log p-k*(U/L)))
    simp_rw [he]
    rw [sum_sub_distrib,← sum_mul,← sum_mul]
    change L*C*(B-(k+1:ℝ)*(U/L)) ≤ L*(C*(B-k*(U/L)))-U*C
    have hl : 0<L := hm
    apply le_of_eq
    field_simp
    ring

theorem supply_lower (hd : 1<D) : log (log D) ≤ supply D+25 := by
  have hl := log_pos hd
  have he := mertens_lower (one_lt_exp_iff.mpr (show 0<log D/16 by positivity))
  rw [log_exp,log_div hl.ne' (by norm_num)] at he
  unfold supply
  linarith [log_le_sub_one_of_pos (show (0:ℝ)<16 by norm_num)]

theorem log_half_floor (hx : 4≤log D) :
    log D/4 ≤ log ⌊exp (log D/2)⌋₊ := by
  have h : exp (log D/4)+1 ≤ exp (log D/2) := by
    have hp := add_one_le_exp (log D/4)
    rw [show log D/2 = log D/4+log D/4 by ring, exp_add]
    nlinarith
  exact (le_log_iff_exp_le (Nat.cast_pos.mpr (Nat.floor_pos.mpr
    (one_le_exp (by linarith))))).mpr
    (by linarith [Nat.lt_floor_add_one (exp (log D/2))])

/-- A factorial lower bound for products below the square-root cutoff. -/
theorem packet_lower (hd : 1<D) (hx : 4≤log D) (hl : 0<supply D) (hk : k ≤ supply D) :
    coefficient (supply D) k ≤ 2*harmonicMass (packet ⌊exp (log D/2)⌋₊ k) := by
  let y := exp (log D/16)
  let P := ⌊y⌋₊.primesLE
  let n := ⌊exp (log D/2)⌋₊
  have hp (p) (h : p ∈ P) := (Nat.mem_primesLE.mp h).2
  have hn : 0<n := Nat.floor_pos.mpr (one_le_exp (by linarith))
  have h := wedge_lower (k:=k) hp hl hn (log_half_floor hx)
  have he : (k:ℝ)*((∑ p ∈ P,weight p)/supply D) ≤ log D/8 := by
    rw [← mul_div_assoc,div_le_iff₀ hl]
    have ha : 1 ≤ y := one_le_exp (by linarith)
    have hb := log_prime_sum ha
    rw [show log y=log D/16 by unfold y;rw [log_exp]] at hb
    have hc : (∑ p ∈ P,weight p) ≤ log D/8 := by unfold P;linarith
    exact (mul_le_mul hk hc (sum_nonneg fun p _ => weight_nonneg p) hl.le).trans_eq
      (mul_comm _ _)
  have hu : (∑ m ∈ packet n k,wedge (log D/4) m) ≤
      (log D/4)*harmonicMass (packet n k) := by
    unfold harmonicMass
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [wedge,← mul_div_assoc,mul_one]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact max_le (by linarith) (sub_le_self _ (log_natCast_nonneg _))
  apply le_of_mul_le_mul_left _ (log_pos hd)
  have hh := (mul_le_mul_of_nonneg_left
    (show log D/8 ≤ log D/4-k*((∑ p ∈ P,weight p)/supply D) by linarith)
    (coefficient_pos hl k).le).trans (h.trans hu)
  change log D*coefficient (supply D) k ≤ log D*(2*harmonicMass (packet n k))
  linarith

end
end ShiftedCofactor
end
