module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Labels

/-! # Logarithmic removal of one prime in a multiplicative interval -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real

theorem charge_pos : 0 < charge := mul_pos (by norm_num) (log_pos (by norm_num))
theorem weight_nonneg (p) : 0 ≤ weight p := div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem capped_dvd (hd : x ∣ n) (hn : 0 < n) (hh : capped n h) : capped x h := by
  intro p hp
  have hx := Nat.pos_of_dvd_of_pos hd hn
  exact ((Nat.factorization_le_iff_dvd hx.ne' hn.ne').mpr hd p).trans
    (hh p (Nat.primeFactors_mono hd hn.ne' hp))

/-- Distinct prime choices weighted by their logarithms suffice, including
when the largest prime is much smaller than the number itself. -/
theorem log_supply (hn : 0 < n) (hh : capped n h) :
    log n ≤ h * ∑ p ∈ n.primeFactors, log p := by
  have he : (n:ℝ)=∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn.ne'
  have hp (p) (h : p ∈ n.primeFactors) : (p:ℝ) ^ n.factorization p ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_primeFactors h).ne')
  apply le_trans (b:=log (∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p)) (congrArg log he).le
  rw [log_prod hp,mul_sum]
  apply sum_le_sum
  intro p h
  rw [log_pow]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hh p h)) (log_natCast_nonneg _)

/-- Chebyshev's estimate in exactly the multiplicative interval needed on
all three edges. The lower endpoint can be arbitrarily small. -/
theorem window (S : Finset ℕ) (hX : 0 < X)
    (hs : ∀ p ∈ S, p.Prime ∧ X ≤ p ∧ (p:ℝ) ≤ 4*X) :
    ∑ p ∈ S, weight p ≤ charge := by
  have hsub : S ⊆ {p ∈ Ioc 0 ⌊4*X⌋₊ | Nat.Prime p} := by
    intro p hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hs p hp).1.pos,Nat.le_floor (hs p hp).2.2⟩,(hs _ hp).1⟩
  have ht := Chebyshev.theta_le_log4_mul_x (show 0 ≤ 4*X by positivity)
  apply (le_of_mul_le_mul_left _ hX)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ S, log p := by
      apply sum_le_sum
      intro p hp
      rw [weight]
      exact (mul_le_mul_of_nonneg_right (hs p hp).2.1 (weight_nonneg p)).trans_eq
        (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hs _ hp).1.ne_zero))
    _ ≤ Chebyshev.theta (4*X) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => log_natCast_nonneg _)
    _ ≤ _ := ht.trans_eq (by unfold charge;ring)

/-- Pairwise comparability suffices. This avoids rounding or choosing a
particular endpoint of the interval in the tree argument. -/
theorem window_ratio (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime)
    (hr : ∀ p ∈ S, ∀ q ∈ S, p ≤ 4*q) :
    ∑ p ∈ S, weight p ≤ charge := by
  rcases S.eq_empty_or_nonempty with he|he
  · simpa only [he,sum_empty] using charge_pos.le
  obtain ⟨x,hx,hmin⟩ := exists_min_image S id he
  apply window S (X:=(x:ℝ)) (by exact_mod_cast (hp x hx).pos)
  intro p h
  exact ⟨hp p h,Nat.cast_le.mpr (hmin p h),by exact_mod_cast hr p h _ hx⟩

end
end ShiftedCofactor
end
