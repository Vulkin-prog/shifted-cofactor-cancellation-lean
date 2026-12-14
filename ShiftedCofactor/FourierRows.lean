module

public import ShiftedCofactor.Entropy

/-! # Fourier rows show the optimal logarithmic coefficient -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

open Real Filter
open scoped ComplexConjugate Topology
variable {N E J F : Finset ℕ} {Y u : ℕ → ℕ → ℂ} {R : ℝ} {L : ℕ}

variable {m i j : ℕ} {ζ : ℂ}


theorem row_orthogonal (hm : 0<m) (hz : IsPrimitiveRoot ζ m) (hi : i<m) (hj : j<m) :
    ∑ n ∈ range m, (ζ^i)^n*conj ((ζ^j)^n) = if i=j then (m:ℂ) else 0 := by
  have hn := hz.norm'_eq_one hm.ne'
  split
  · next h =>
      rw [h]
      simp only [Complex.mul_conj',norm_pow,hn,one_pow,Complex.ofReal_one];simp
  next h =>
    let z := ζ^i*conj (ζ^j)
    have he : z≠1 := by
      intro he
      have hu : ζ^j*conj (ζ^j)=1 := by simp only [Complex.mul_conj',norm_pow,hn,one_pow,Complex.ofReal_one]
      exact h (hz.pow_inj hi hj (mul_right_cancel₀
        (show conj (ζ^j)≠0 by simp [hz.ne_zero hm.ne']) (he.trans hu.symm)))
    have hv : z^m=1 := by
      unfold z
      rw [mul_pow,← map_pow,pow_right_comm ζ i m,pow_right_comm ζ j m,
        hz.pow_eq_one,one_pow,one_pow,map_one,mul_one]
    have hh := geom_sum_mul z m
    rw [hv,sub_self] at hh
    have hu := (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr he)
    simpa only [z,mul_pow,map_pow] using hu

theorem row_parseval (hm : 0<m) (hz : IsPrimitiveRoot ζ m) (a : ℕ → ℂ) :
    ∑ n ∈ range m, ‖∑ j ∈ range m,a j*(ζ^j)^n‖^2 =
      m*∑ j ∈ range m, ‖a j‖^2 := by
  let w (n j : ℕ) := a j*(ζ^j)^n
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_sum,mul_sum]
  simp only [Complex.ofReal_pow,← Complex.mul_conj',map_sum,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm,sum_eq_single_of_mem i hi]
  · have he (n : ℕ) : w n i*conj (w n i)=a i*conj (a i) := by
      simp only [w,Complex.mul_conj',norm_mul,norm_pow,hz.norm'_eq_one hm.ne',one_pow,mul_one]
    simp only [w] at he
    simp_rw [he,sum_const,card_range,nsmul_eq_mul]
  intro j hj hn
  have hv (n : ℕ) :
      w n j*conj (w n i)=a j*conj (a i)*((ζ^j)^n*conj ((ζ^i)^n)) := by
    simp only [w,map_mul]; ring
  simp only [w] at hv
  simp_rw [hv]
  rw [← mul_sum,row_orthogonal hm hz (mem_range.mp hj) (mem_range.mp hi),
    ite_eq_right hn,mul_zero]

theorem row_flat (hm : 0<m) (hz : IsPrimitiveRoot ζ m) {a : ℕ → ℂ}
    (ha : boundedTest a) :
    ∑ n ∈ range m, ‖∑ j ∈ range m,a j*(ζ^j)^n‖ ≤ m*√m := by
  have he := sum_mul_sq_le_sq_mul_sq (range m) (fun n => ‖∑ j ∈ range m,a j*(ζ^j)^n‖)
    (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,card_range,nsmul_eq_mul,row_parseval hm hz] at he
  have ht := sum_le_card_nsmul (range m) (fun j => ‖a j‖^2) 1
    (fun j _ => pow_le_one₀ (norm_nonneg _) (ha j))
  rw [card_range,nsmul_eq_mul,mul_one] at ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _),sq (m:ℝ)]
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity))

end
end ShiftedCofactor
end
