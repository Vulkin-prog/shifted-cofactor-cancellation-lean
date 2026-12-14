module

public import ShiftedCofactor.FourierRows

/-! # Sharp coefficient for general complex matrices -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

open Real Filter
open scoped ComplexConjugate Topology
variable {N E J F : Finset ℕ} {Y u : ℕ → ℕ → ℂ} {R : ℝ} {L : ℕ}

variable {m i j : ℕ} {ζ : ℂ}


theorem fourier_norm (hm : 0<m) (hz : IsPrimitiveRoot ζ m) :
    cutBound (range m) (range m) (fun n j => (ζ^j)^n/(m:ℂ)^2) (1/√m) := by
  intro a T ha ht
  have hm' : 0<(m:ℝ) := Nat.cast_pos.mpr hm
  have he : 1/√(m:ℝ)=m*√m/(m:ℝ)^2 := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [mul_assoc,mul_self_sqrt hm'.le]
    ring
  apply (norm_sum_le _ _).trans
  rw [he]
  apply le_trans _ (div_le_div_of_nonneg_right (row_flat hm hz ha) (by positivity))
  rw [sum_div]
  apply sum_le_sum
  intro n _
  rw [norm_mul]
  apply le_trans (mul_le_of_le_one_right (norm_nonneg _) (ht n))
  simp_rw [← mul_div_assoc,← sum_div,norm_div,norm_pow,Complex.norm_natCast]
  exact le_rfl

/-- In the matrix setting the coefficient two in front of log(1/R)
cannot be increased. This example makes no assertion of arithmetic
sharpness for the restricted family of divisor matrices. -/
theorem sharp_message (hm : 0<m) :
    ∃ (Y : ℕ → ℕ → ℂ) (w K : ℕ → ℕ → ℝ),
    cutBound (range m) (range m) Y (1/√m) ∧ dominated (range m) (range m) Y w ∧
    channel (range m) K ∧ (∑ n ∈ range m,∑ d ∈ range m,w n d)=1 ∧
    entropyBound (range m) (range m) w K (log m) ∧
    messageValue (range m) (range m) Y K (fun _ => 1) = 1 := by
  let ζ := Complex.exp (2*Real.pi*Complex.I/m)
  have hz : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp _ hm.ne'
  let Y (n j : ℕ) := (ζ^j)^n/(m:ℂ)^2
  let p := 1/(m:ℝ)^2
  let w (_ _ : ℕ) := p
  let K (d j : ℕ) := if d=j then (1:ℝ) else 0
  have hm' : 0<(m:ℝ) := Nat.cast_pos.mpr hm
  have h₁ (n j : ℕ) : ‖Y n j‖=p := by
    simp only [Y,norm_div,norm_pow,hz.norm'_eq_one hm.ne',one_pow,Complex.norm_natCast,p]
  have hp : 0<p := by unfold p;positivity
  have hn : (m:ℝ)*(m*p)=1 := by unfold p;field_simp
  have hs (n : ℕ) : ∑ d ∈ range m,w n d=m*p := by simp [w]
  have h₂ (n j : ℕ) :
      joint (range m) w K n j=if j ∈ range m then p else 0 := by
    simp [joint,w,K,mul_ite]
  refine ⟨Y,w,K,fourier_norm hm hz,fun n _ j _ => (h₁ n j).le,
    fun d _ => ⟨fun j => by unfold K;split <;> norm_num,hasSum_ite_eq' d 1⟩,?_,?_,?_⟩
  · simp only [hs,sum_const,card_range,nsmul_eq_mul,hn]
  · intro J
    have hl := log_nonneg (show (1:ℝ)≤m by exact_mod_cast hm)
    have hh (n : ℕ) : ∑ j ∈ J,joint (range m) w K n j*
        log ((∑ d ∈ range m,w n d)/joint (range m) w K n j) ≤ m*(p*log m) := by
      simp_rw [hs,h₂]
      have he (j : ℕ) : (if j ∈ range m then p else 0)*
          log (m*p/(if j ∈ range m then p else 0)) =
          if j ∈ range m then p*log m else 0 := by
        split
        · rw [mul_div_cancel_right₀ _ hp.ne']
        simp
      simp_rw [he]
      rw [← sum_filter]
      have hu : {j ∈ J | j ∈ range m} ⊆ range m := fun _ h => (mem_filter.mp h).2
      apply (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity)).trans_eq
      rw [sum_const,card_range,nsmul_eq_mul]
    apply (sum_le_sum (s:=range m) (fun n _ => hh n)).trans_eq
    rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc (m:ℝ) p,← mul_assoc,hn,one_mul]
  have hv (n j : ℕ) :
      ‖report (range m) Y K (fun _ => 1) n j‖ = if j ∈ range m then p else 0 := by
    simp [report,K,apply_ite Complex.ofReal,mul_ite]
    split <;> simp [h₁]
  unfold messageValue
  simp_rw [hv]
  have hx : ∑' j, (if j ∈ range m then p else 0)=m*p := by
    rw [tsum_eq_sum (s:=range m) (fun j hj => ite_eq_right hj)]
    rw [sum_congr rfl (g:=fun _ => p) (fun j hj => ite_eq_left hj),sum_const,
      card_range,nsmul_eq_mul]
  rw [hx,sum_const,card_range,nsmul_eq_mul,hn]

/-- Entropy may increase along the sequence. In applications G is
any diverging lower bound for the reciprocal unassisted norm. -/
theorem message_decay (G H M : ℕ → ℝ) (hg : Tendsto G atTop atTop)
    (hh : Tendsto (fun i => H i/log (G i)) atTop (𝓝 0))
    (hm : ∀ᶠ i in atTop,0≤M i ∧ 2*(1+log (G i))*M i ≤ H i+2*G i*(√2*(1/G i))) :
    Tendsto M atTop (𝓝 0) := by
  have hv := (tendsto_log_atTop.comp hg).const_div_atTop (2*√2)
  have ht := (hh.add hv).div_const 2
  rw [add_zero,zero_div] at ht
  apply tendsto_const_nhds.squeeze' ht (hm.mono fun _ h => h.1)
  filter_upwards [hg.eventually (eventually_gt_atTop 1),hm] with i hi hs
  have he := log_pos hi
  have hu : 2*G i*(√2*(1/G i))=2*√2 := by
    have := zero_lt_one.trans hi
    field_simp
  change M i≤(H i/log (G i)+2*√2/log (G i))/2
  rw [← add_div,le_div_iff₀ (by norm_num : (0:ℝ)<2),le_div_iff₀ he]
  linarith [hs.1,hs.2]


end
end ShiftedCofactor
end
