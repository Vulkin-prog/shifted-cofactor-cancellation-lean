module

public import ShiftedCofactor.Signs
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Threshold, strict monotonicity, and the half-layer example -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

theorem J_continuous : Continuous J :=
  (continuous_mul_log.comp (continuous_const.add continuous_id)).sub continuous_mul_log

theorem J_derivative (hr : 0<r) : HasDerivAt J (log (1+r)-log r) r := by
  have hh := (hasDerivAt_mul_log (show (1:ℝ)+r≠0 by positivity)).comp r
    ((hasDerivAt_id' r).const_add 1)
  have ht := hh.sub (hasDerivAt_mul_log hr.ne')
  rw [mul_one,add_sub_add_right_eq_sub] at ht
  exact ht

/-- Strict monotonicity including the endpoint at zero. -/
theorem J_strict : StrictMonoOn J (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) J_continuous.continuousOn
  intro r hr
  rw [interior_Ici,Set.mem_Ioi] at hr
  rw [(J_derivative hr).deriv]
  exact sub_pos.mpr (log_lt_log hr (by linarith))

theorem half_subcritical : J (1/2)<1 := by
  have hx : (1+1/2:ℝ)^3*2 < exp 2 := by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith [exp_one_gt_d9]
  have hh := (log_lt_iff_lt_exp (by norm_num : (0:ℝ)<(1+1/2)^3*2)).mpr hx
  rw [log_mul (by norm_num) (by norm_num),log_pow] at hh
  unfold J
  rw [log_div (by norm_num) (by norm_num),log_one]
  push_cast at hh
  linarith

/-- An exact characterization of the root, avoiding a decimal cutoff. -/
theorem root_unique :
    ∃! s : ℝ, 0≤s ∧ J s=1 := by
  have h₁ : 1<J 1 := by
    unfold J
    rw [log_one,one_add_one_eq_two]
    linarith [log_two_gt_d9]
  obtain ⟨s,⟨hs,ht⟩,he⟩ := intermediate_value_Ioo
    (by norm_num : (1:ℝ)/2≤1) J_continuous.continuousOn
    (show (1:ℝ) ∈ Set.Ioo (J (1/2)) (J 1) from ⟨half_subcritical,h₁⟩)
  have hp : 0≤s := by linarith
  exact ⟨s,⟨hp,he⟩,fun x h => J_strict.injOn h.1 hp (h.2.trans he.symm)⟩

/-- Every parameter of the old one-sided method fails at the half
layer, with a common positive gap. -/
theorem half_one_sided (ht : 1<t) : 51/50 ≤ 1/2*log (1+t)+1/t := by
  have ht₀ := zero_lt_one.trans ht
  have hh := log_le_sub_one_of_pos (show 0<4/(1+t) by positivity)
  rw [log_div (by norm_num) (by positivity),show (4:ℝ)=2^2 by norm_num,log_pow] at hh
  push_cast at hh
  have hl : -(173:ℝ)/1000 ≤ 1/t-2/(1+t) := by
    field_simp
    nlinarith [sq_nonneg (t-827/346)]
  rw [div_eq_mul_one_div (2^2 : ℝ)] at hh
  rw [div_eq_mul_one_div (2:ℝ)] at hl
  linarith [log_two_gt_d9]

/-- The half layer on every widening window. This includes the example
with lower endpoint D and width log log D in Section 7. -/
theorem half_layer {d₀ l v : ℕ → ℝ} {K : ℕ → ℕ}
    (he : experiment d₀ l v K (1/2)) (hb : 0<b) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ i in atTop,
      0<normalizer (d₀ i) (l i) (v i) (K i) ∧
      δ*normalizer (d₀ i) (l i) (v i) (K i) ≤
        weightPairs (successful (d₀ i) (K i) b (band (l i) (v i))) :=
  positive_recovery he (by norm_num) (by norm_num) half_subcritical hb

end
end ShiftedCofactor
end
