module

public import ShiftedCofactor.FourPhases

/-! # Two exact moments and a quartic minorant -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

open Real
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : Finset ι} {i : ι}


theorem phase_moments (u : ι → ℂ) (S : Finset ι) :
    ∑ φ : ι → Fin 4, ‖mix u S φ‖^2 =
      (Fintype.card (ι → Fin 4):ℝ)*(∑ j ∈ S, ‖u j‖^2) ∧
    ∑ φ : ι → Fin 4, ‖mix u S φ‖^4 =
      (Fintype.card (ι → Fin 4):ℝ)*(2*(∑ j ∈ S, ‖u j‖^2)^2-∑ j ∈ S, ‖u j‖^4) := by
  induction S using Finset.induction_on with
  | empty => simp [mix]
  | @insert i S hi ih =>
    have h₁ := four_rotations hi u (fun x => ‖x‖^2)
      (fun x z => ‖x‖^2+‖z‖^2) two_average
    have h₂ := four_rotations hi u (fun x => ‖x‖^4)
      (fun x z => ‖x‖^4+4*‖x‖^2*‖z‖^2+‖z‖^4) four_average
    rw [h₁,h₂,sum_insert hi,sum_insert hi]
    simp only [norm_mul,tone_unit,one_mul,sum_add_distrib,sum_const,nsmul_eq_mul,
      card_univ,← sum_mul,← mul_sum,ih.1,ih.2]
    constructor <;> ring

/-- A quartic polynomial beneath the absolute value, tangent at sqrt(2A). -/
theorem below_norm (x z : ℝ) (hx : 0≤x) (hz : 0≤z) :
    3*z^2*x^2-x^4 ≤ 2*z^3*x := by
  have hh := mul_nonneg (mul_nonneg hx (show 0≤x+2*z by positivity)) (sq_nonneg (x-z))
  linarith

omit [DecidableEq ι] in
theorem from_moments (x : ι → ℝ) (hx : ∀ i,0≤x i) {A : ℝ} (ha : 0≤A)
    (he : ∑ i,x i^2=(Fintype.card ι:ℝ)*A)
    (hf : ∑ i,x i^4≤(Fintype.card ι:ℝ)*(2*A^2)) :
    (Fintype.card ι:ℝ)*√A ≤ √2*∑ i,x i := by
  rcases ha.eq_or_lt with ha|ha
  · rw [← ha,sqrt_zero,mul_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => hx _)
  let z := √(2*A)
  have hz : 0<z := by unfold z;positivity
  have hz' : z^2=2*A := sq_sqrt (by positivity)
  have hv := sum_le_sum (s:=univ) (fun i _ => below_norm (x i) z (hx i) hz.le)
  rw [sum_sub_distrib,← mul_sum,← mul_sum,he,hz',pow_succ z 2,hz'] at hv
  have hu : (Fintype.card ι:ℝ)*z≤2*∑ i,x i := by
    apply le_of_mul_le_mul_left _ (show 0<2*A*z by positivity)
    rw [show 2*A*z*((Fintype.card ι:ℝ)*z)=2*A*(Fintype.card ι:ℝ)*z^2 by ring,hz']
    linarith
  unfold z at hu
  rw [sqrt_mul (by norm_num)] at hu
  apply le_of_mul_le_mul_left _ (show 0<√(2:ℝ) by positivity)
  rw [← mul_assoc (√(2:ℝ)) (√(2:ℝ)),mul_self_sqrt (by norm_num)]
  linarith

theorem phase_mean (u : ι → ℂ) (S : Finset ι) :
    (Fintype.card (ι → Fin 4):ℝ)*√(∑ j ∈ S, ‖u j‖^2) ≤
      √2*∑ φ : ι → Fin 4, ‖mix u S φ‖ := by
  have h := phase_moments u S
  apply from_moments _ (fun _ => norm_nonneg _) (sum_nonneg fun _ _ => by positivity) h.1
  rw [h.2]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sum_nonneg fun _ _ => by positivity))
    (Nat.cast_nonneg _)

end
end ShiftedCofactor
end
