module

public import ShiftedCofactor.DyadicCollision

/-! # Arbitrarily small total collision probability on rough dyads -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

theorem high_scale : Tendsto (fun x : ℕ => 2*x+4) atTop atTop :=
  tendsto_atTop_mono (fun _ => by dsimp;omega) tendsto_id

theorem losses_vanish (ht : 0<η) (hc : 0<c) (r : ℝ) :
    Tendsto (fun x : ℕ => totalLoss r η c (2*x+4) x) atTop (𝓝 0) := by
  have ha : 0<perturb η := by unfold perturb;positivity
  have hm := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp high_scale
  have hv := tendsto_exp_atBot.comp (hm.const_mul_atTop_of_neg (neg_neg_of_pos (sq_pos_of_pos ha)))
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ)≤6/7 by norm_num) (by norm_num)
  have he := (((hv.mul_const (1-exp (-(perturb η)^2))⁻¹).add
    (hg.const_mul 3)).const_mul front).mul_const (12*charge*exp 30+1)
  have hw := ((cost_tends_to_zero hc r).comp high_scale).mul_const (32*exp 46*exp 30)
  simpa only [totalLoss,discarded,Function.comp_def,zero_mul,mul_zero,add_zero] using he.add hw

theorem lower_vanishes (ht : 0<η) :
    Tendsto (fun A : ℝ => front*exp (-(perturb η)^2*log (log A))) atTop (𝓝 0) := by
  have ha : 0<perturb η := by unfold perturb;positivity
  have hm := tendsto_log_atTop.comp tendsto_log_atTop
  have hv := tendsto_exp_atBot.comp (hm.const_mul_atTop_of_neg (neg_neg_of_pos (sq_pos_of_pos ha)))
  simpa only [Function.comp_def,mul_zero] using hv.const_mul front

theorem ready_eventually (h : ℕ) : ∀ᶠ A : ℝ in atTop,ready A h := by
  filter_upwards [eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),eventually_ge_atTop (exp (exp h))]
    with A ha hb hc using ⟨ha,hb,hc⟩

/-- For each desired relative error and sufficiently large sieve cutoff,
all sufficiently large dyad pairs work. The bases are independent.
The assertion is uniform even for bounded positive layer orders. -/
theorem uniform_collisions (hc : margin r η c) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ x : ℕ in atTop, ∃ R : ℝ, ∀ D A : ℝ, R≤D → R≤A → ∀ k : ℕ,
      (k:ℝ)+1 ≤ (r+η/4)*log (log D) →
      0<harmonicMass (layer D (k+1)) ∧
      ∀ T : Finset (ℕ × ℕ), (∀ b ∈ T,b.1 ∈ layer D (k+1) ∧
        b.2 ∈ sieved A (2*x+4) ∧ rival D (k+1) b.1 b.2) →
        weightPairs T ≤ ε*rho (2*x+4)*harmonicMass (layer D (k+1)) := by
  have ht := hc.2.2.1
  have hy := (tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp high_scale).const_mul_atTop ht
  filter_upwards [(losses_vanish ht hc.2.2.2.1 r).eventually (gt_mem_nhds
    (show 0<ε/2 by positivity)),hy.eventually (eventually_ge_atTop 4)] with x hx h₀
  let h := 2*x+4
  have hp := rho_pos h
  obtain ⟨R,hR⟩ := eventually_atTop.mp (((fits hc).and (ready_eventually h)).and
    ((lower_vanishes ht).eventually (gt_mem_nhds (show 0<ε/2*rho h by positivity))))
  refine ⟨R,fun D A hd ha k hk => ?_⟩
  have hd' := (hR D hd).1.1 k hk
  have hv := layer_pos hd'
  refine ⟨hv,fun T hT => ?_⟩
  apply (dyadic_collisions (x:=x) hc hd' (hR A ha).1.2
    (by unfold h;omega) h₀ (by unfold h;omega) hT).trans
  rw [mul_comm (ε*_)]
  apply mul_le_mul_of_nonneg_left _ hv.le
  change totalLoss r η c h x < ε/2 at hx
  have hu : front*exp (-(perturb η)^2*log (log A)) < ε/2*rho h := (hR A ha).2
  change _ ≤ ε*rho h
  linarith [mul_le_mul_of_nonneg_right hx.le hp.le]

end
end ShiftedCofactor
end
