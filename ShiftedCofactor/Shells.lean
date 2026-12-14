module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Pool

/-! # A uniform bound for all dyadic exchange shells -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

variable {D A : ℝ} {q w : Quad} {o i l : Fin 4} {τ υ : Triple}

open Real
variable {η c : ℝ} {S : Finset Quad}

open Filter
open scoped Topology

theorem cost_nonneg (hr : 0 < r) (hc : 0 < c) (h : ℕ) : 0 ≤ cost r c h := by
  have : 0 < 1-exp (-(c/4)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have := charge_pos
  unfold cost
  positivity

/-- The cubic price for prime powers is absorbed uniformly in the
two dyadic parameters. -/
theorem cost_tends_to_zero (hc : 0<c) (r : ℝ) :
    Tendsto (cost r c) atTop (𝓝 0) := by
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3:ℕ) (c/4)
    (by positivity)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  simp only [Function.comp_def,rpow_natCast] at he
  unfold cost
  simpa only [mul_zero] using he.const_mul (80*charge^3*r⁻¹*(2/c+1)*(1-exp (-(c/4)))⁻¹)

theorem decay_per_shell (hc : 0<c) (hj : h≤j) :
    ((j:ℝ)+1)*exp (-c*j) ≤ (2/c+1)*exp (-(c/4)*h)*exp (-(c/4))^j := by
  have he : (j:ℝ)+1 ≤ (2/c+1)*exp (c*j/2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
    field_simp
    nlinarith [show (0:ℝ) ≤ j*c^2 by positivity]
  apply (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans
  rw [mul_assoc,← exp_add,← exp_natCast_mul,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) hc.le]

theorem sum_shells (T : Finset ℕ) (hc : 0<c) (hj : ∀ j ∈ T,h≤j) :
    (∑ j ∈ T, ((j:ℝ)+1)*exp (-c*j)) ≤
    (2/c+1)*exp (-(c/4)*h)*(1-exp (-(c/4)))⁻¹ := by
  have hg := hasSum_geometric_of_lt_one (exp_pos (-(c/4))).le
    (exp_lt_one_iff.mpr (by linarith))
  apply (sum_le_sum fun j h => decay_per_shell hc (hj j h)).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (hg.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq hg.tsum_eq

theorem single_shell (hc : margin r η c) (hh : 4 ≤ h) (hh' : 4 ≤ η*h)
    (hd : 1<D) (ha : 1<A)
    (he : ∀ q ∈ S, exchange D A r η h k q)
    (hj : ∀ q ∈ S, scale (q 1)=j) :
    (∑ q ∈ S, mass q) ≤
      (80*h^3*charge^3*r⁻¹*baseMass D A h k)*(((j:ℝ)+1)*exp (-c*j)) := by
  have hm (q) (hq : q ∈ S) : account q ∈ range (j+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((min_le_left _ _).trans_eq (hj q hq)))
  rw [← sum_fiberwise_of_maps_to hm]
  let K := 20*h^3*charge^3*r⁻¹*baseMass D A h k*exp (-c*j)
  calc
    _ ≤ ∑ _ ∈ range (j+1), ∑ _ : Fin 4, K := by
      apply sum_le_sum
      intro s hs
      rw [← sum_fiberwise _ root]
      apply sum_le_sum
      intro o _
      exact class_estimate hc hh hh' hd ha (Nat.le_of_lt_succ (mem_range.mp hs))
        (fun q hq => he q (mem_filter.mp (mem_filter.mp hq).1).1)
        (fun q hq => hj q (mem_filter.mp (mem_filter.mp hq).1).1)
        (fun _ hq => (mem_filter.mp (mem_filter.mp hq).1).2)
        (fun _ hq => (mem_filter.mp hq).2)
    _ = _ := by simp [K]; ring

/-- Complete finite exchange theorem. This bound counts all regular
quadruples, without coprimality or a comparison between D and A. -/
theorem all_exchanges (hc : margin r η c) (hh : 4 ≤ h) (hh' : 4 ≤ η*h)
    (hd : 1<D) (ha : 1<A)
    (he : ∀ q ∈ S, exchange D A r η h k q) :
    (∑ q ∈ S, mass q) ≤ cost r c h*baseMass D A h k := by
  let e := fun q : Quad => scale (q 1)
  have hj (j) (hj : j ∈ S.image e) : h≤j := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    exact (main_scale (he _ hq)).2
  rw [← sum_fiberwise_of_maps_to (fun q hq => mem_image_of_mem e (show q ∈ S from hq))]
  apply (sum_le_sum fun j (_ : j ∈ S.image e) => single_shell (j:=j) hc hh hh' hd ha
    (fun q hq => he q (mem_filter.mp hq).1) (fun _ hq => (mem_filter.mp hq).2)).trans
  rw [← mul_sum]
  have hr := hc.1
  have ht := base_nonneg (h:=h) (k:=k) hd ha
  have := charge_pos
  apply (mul_le_mul_of_nonneg_left (sum_shells _ hc.2.2.2.1 hj) (by positivity)).trans_eq
  unfold cost
  ring

end
end ShiftedCofactor
end
