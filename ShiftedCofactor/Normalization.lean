module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Exceptions

/-! # Normalization simultaneously over all thin layers -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

theorem parameters (hc : margin r η c) : 0<η ∧ η<1 ∧ r+η/2≤1 := by
  have hr := hc.1
  have ht := hc.2.2.1
  have hs := hc.2.2.2.2.1
  unfold excess at hs
  exact ⟨ht,by linarith,by linarith⟩

theorem fits_any (hr : 0≤r) (ht : 0<η) (ht' : r+η/2≤1) :
    ∀ᶠ D : ℝ in atTop, ∀ k : ℕ,
    (k:ℝ)+1 ≤ (r+η/4)*log (log D) → fit D r η k := by
  filter_upwards [left_mass,layer_lower,eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_gt_atTop (100/η+25))]
    with D hL hK hd hl hh
  change log (log D)>100/η+25 at hh
  have he : 100/η<log (log D)-25 := by linarith
  have hs : 0<supply D := by linarith [supply_lower hd,show 0<100/η by positivity]
  intro k hk
  have hw : k ≤ (r+η/2)*supply D := by
    have hu := mul_le_mul_of_nonneg_left (supply_lower hd)
      (show 0≤r+η/2 by positivity)
    linarith [(div_lt_iff₀ ht).mp he]
  have hv := hw.trans (mul_le_of_le_one_left hs.le ht')
  exact ⟨hd,hl,hs,hw,by linarith [mul_nonneg ht.le (log_nonneg hl)],hK _ hv,hL _ hv⟩

/-- This stronger formulation allows every positive layer order below
the limiting cap, with no lower bound on the ratio. -/
theorem fits (hc : margin r η c) : ∀ᶠ D : ℝ in atTop, ∀ k : ℕ,
    (k:ℝ)+1 ≤ (r+η/4)*log (log D) → fit D r η k := by
  obtain ⟨h₁,_,h₂⟩ := parameters hc
  exact fits_any hc.1.le h₁ h₂

theorem layer_pos (hd : fit D r η k) : 0<harmonicMass (layer D (k+1)) := by
  obtain ⟨h₁,_,h₃,_,_,h₆,_⟩ := hd
  exact pos_of_mul_pos_right ((coefficient_pos h₃ _).trans_le h₆)
    (mul_nonneg (by norm_num) (log_pos h₁).le)

theorem d_exceptions (hc : margin r η c) (hd : fit D r η k) (hh : 2*x+2≤h)
    (ht : ∀ n ∈ F,n ∈ layer D (k+1)) (he : ∀ n ∈ F,¬usual r η h n) :
    harmonicMass F ≤ discarded η h x*harmonicMass (layer D (k+1)) := by
  obtain ⟨h₁,h₂,h₃⟩ := parameters hc
  have hp := layer_pos hd
  obtain ⟨hd,hl,hs,hk,_,hv,_⟩ := hd
  apply exceptional h₁ hp.le (fun j _ h =>
    d_profile h₁ h₂ hc.1.le h₃ hd hl hs hk hv (fun _ h' => ht _ (h h'))) _ he
  intro G hG hg
  have hh₁ := charge_pos
  have hh₂ := log_pos hd
  have hk' := hk.trans (mul_le_of_le_one_left hs.le h₃)
  have hb := layer_envelope (t:=1) hd hs (by rwa [one_mul] : (k:ℝ) ≤ 1*supply D)
    hk' reciprocal_mild (by norm_num : (0:ℝ)≤46) (primeSupply hd hl)
    (fun _ h => ht _ (hG h))
  rw [one_mul] at hb
  have hd' (n) (h : n ∈ G) : inside D n := by
    obtain ⟨ha,hb,_⟩ := (in_layer hd).mp (ht _ (hG h))
    exact ⟨ha,hb⟩
  have hw := power_bound (zero_lt_one.trans hd) hd' reciprocal_mild
    (mul_nonneg (exp_pos _).le (coefficient_pos hs _).le) hb hg hh
  have hn := mul_le_mul (exp_le_exp.mpr (by norm_num : (46:ℝ)≤60)) hv
    (coefficient_pos hs _).le (exp_pos _).le
  apply le_of_mul_le_mul_left _ hh₂
  apply hw.trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hn (by positivity)) (by positivity)).trans_eq
  unfold front;ring

theorem m_exceptions (hc : margin r η c) (ha : ready A h) (hh : 2*x+2≤h)
    (ht : ∀ n ∈ F,inside A n ∧ rough n h) (he : ∀ n ∈ F,¬usual 1 η h n) :
    harmonicMass F ≤ discarded η h x*rho h := by
  obtain ⟨h₁,h₂,_⟩ := parameters hc
  have hp := rho_pos h
  have hA := zero_lt_one.trans ha.1
  apply exceptional h₁ hp.le (fun j _ h =>
    m_profile h₁ h₂ ha (fun _ h' => ht _ (h h'))) _ he
  intro G hG hg
  have hh₁ := charge_pos
  have hh₂ := log_pos ha.1
  have ht' (n) (h : n ∈ G) := ht n (hG h)
  have hb := right_envelope reciprocal_mild hA ht' (right_upper ha)
  have hw := power_bound hA (fun n h => (ht' _ h).1) reciprocal_mild
    (by positivity) hb hg hh
  have hn := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by norm_num : (30:ℝ)≤60))
      hh₂.le) hp.le
  apply le_of_mul_le_mul_left _ hh₂
  apply hw.trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hn (by positivity)) (by positivity)).trans
  unfold front
  linarith only [show 0<log A*charge*exp 60*(6/7)^x*rho h by positivity]

end
end ShiftedCofactor
end
