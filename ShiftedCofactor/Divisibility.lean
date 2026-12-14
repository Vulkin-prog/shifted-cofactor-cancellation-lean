module

public import ShiftedCofactor.Weighted

/-! # Divisibility estimates including both endpoints -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

variable {U V : ℝ}

theorem window_upper (hu : 0<U) (hv : U≤V) :
    harmonicMass (band U V) ≤ 1+log (V/U) := by
  by_cases hx : 1≤U
  · linarith [(abs_le.mp (width_estimate hx hv)).2]
  have hp := hu.trans_le hv
  by_cases hy : 1≤V
  · have he : ⌊U⌋₊=0 := Nat.eq_zero_of_le_zero (by
      have : ⌊U⌋₊<1 := (Nat.floor_lt hu.le).mpr (by push_cast;linarith)
      omega)
    rw [band,he,harmonic_Ioc,log_div hp.ne' hu.ne']
    linarith [harmonic_floor_le_one_add_log _ hy,log_nonpos hu.le (not_le.mp hx).le]
  have he : ⌊V⌋₊=0 := Nat.eq_zero_of_le_zero (by
    have : ⌊V⌋₊<1 := (Nat.floor_lt hp.le).mpr (by push_cast;linarith)
    omega)
  have ht := log_nonneg ((one_le_div hu).mpr hv)
  simp [band,he,harmonicMass]
  linarith

theorem divide_harmonic (_hp : 0<p) (hf : ∀ n ∈ F,p∣n) :
    harmonicMass F=1/(p:ℝ)*harmonicMass (F.image (· / p)) := by
  have hi : Set.InjOn (· / p) ↑F := by
    intro a ha b hb he
    exact (Nat.mul_div_cancel' (hf a ha)).symm.trans
      ((congrArg (p*·) he).trans (Nat.mul_div_cancel' (hf b hb)))
  rw [harmonicMass,harmonicMass,sum_image hi,mul_sum]
  apply sum_congr rfl
  intro m hm
  have he : (p:ℝ)*↑(m/p:ℕ)=m := by exact_mod_cast Nat.mul_div_cancel' (hf m hm)
  rw [← he]
  ring

theorem band_mem (hu : 0<U) (hv : U≤V) :
    n ∈ band U V ↔ U<n ∧ (n:ℝ)≤V := by
  rw [band,mem_Ioc,Nat.floor_lt hu.le,Nat.le_floor_iff (hu.le.trans hv)]

theorem quotient_interval (hp : 0<p) (hu : 0<U) (hv : U≤V)
    (ht : ∀ n ∈ F,n ∈ band U V ∧ p∣n) :
    F.image (· / p) ⊆ band (U/p) (V/p) := by
  have hp' : (0:ℝ)<p := Nat.cast_pos.mpr hp
  intro m hm
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
  have hd : (↑(n/p:ℕ):ℝ)*p=n := by exact_mod_cast Nat.div_mul_cancel (ht n hn).2
  rw [band_mem (by positivity) (div_le_div_of_nonneg_right hv hp'.le),
    div_lt_iff₀ hp',le_div_iff₀ hp',hd]
  exact (band_mem hu hv).mp (ht n hn).1

/-- Every prescribed divisor costs at most three times its reciprocal,
uniformly in all windows of harmonic mass at least one. -/
theorem divides_band (hp : 0<p) (hu : 1≤U) (hv : U≤V)
    (hw : 1≤harmonicMass (band U V))
    (ht : ∀ n ∈ F,n ∈ band U V ∧ p∣n) :
    harmonicMass F ≤ 1/(p:ℝ)*(3*harmonicMass (band U V)) := by
  have hp' : (0:ℝ)<p := by positivity
  have hu' := zero_lt_one.trans_le hu
  rw [divide_harmonic hp (fun n h => (ht n h).2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hb := window_upper (show 0<U/p by positivity) (div_le_div_of_nonneg_right hv hp'.le)
  rw [div_div_div_cancel_right₀ hp'.ne'] at hb
  apply (hm_subset (quotient_interval hp hu' hv ht)).trans
  linarith [(abs_le.mp (width_estimate hu hv)).1]

end
end ShiftedCofactor
end
