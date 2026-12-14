module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Abel

/-! # Exact conditioning on arbitrary widening harmonic windows -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

variable {Q : ℕ → Prop} {δ U V : ℝ} {l v : ℕ → ℝ}

theorem band_add (h : U≤X) (h' : X≤V) :
    harmonicMass (band U X)+harmonicMass (band X V)=harmonicMass (band U V) := by
  have hd : Disjoint (band U X) (band X V) := by
    rw [disjoint_left]
    intro n hu hv
    exact (mem_Ioc.mp hv).1.not_ge (mem_Ioc.mp hu).2
  unfold harmonicMass
  rw [← sum_union hd,band,band,band,Ioc_union_Ioc_eq_Ioc (Nat.floor_mono h) (Nat.floor_mono h')]

theorem width_estimate (hu : 1≤U) (hv : U≤V) :
    |harmonicMass (band U V)-log (V/U)| ≤ 1 := by
  have hu' := zero_lt_one.trans_le hu
  have hv' := hu'.trans_le hv
  have hh := band_add hu'.le hv
  simp only [band,Nat.floor_zero,harmonic_Ioc] at hh
  rw [log_div hv'.ne' hu'.ne',abs_le]
  unfold band
  constructor <;> linarith [log_le_harmonic_floor _ hu'.le,log_le_harmonic_floor _ hv'.le,
    harmonic_floor_le_one_add_log _ hu,harmonic_floor_le_one_add_log _ (hu.trans hv)]

theorem band_diverges (hw : widening l v) :
    Tendsto (fun n => harmonicMass (band (l n) (v n))) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [hw.1,hw.2.eventually (eventually_ge_atTop (b+1))] with n h e
  linarith [(abs_le.mp (width_estimate h.1 h.2)).1]

/-- Transfer valid even if the logarithmic width grows arbitrarily slowly. -/
theorem window_transfer (hw : widening l v) (ht : Tendsto (frequency Q) atTop (𝓝 δ)) :
    Tendsto (fun n => hcount Q ⌊l n⌋₊ ⌊v n⌋₊/harmonicMass (band (l n) (v n)))
      atTop (𝓝 δ) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨C,hc,hh⟩ := discrepancy_bound ht (show 0<ε/2 by positivity)
  have hd := band_diverges hw
  filter_upwards [hw.1,hd.eventually (eventually_gt_atTop 0),
    (hd.const_div_atTop (2*(ε/2+C))).eventually_lt_const (show 0<ε/2 by positivity)]
    with n h h₀ h₁
  let H := harmonicMass (band (l n) (v n))
  have hp : 0<H := h₀
  have hs := abel_window (show 0≤ε/2 by positivity) hc hh (Nat.floor_mono h.2)
  have hy : 2*(ε/2+C)<ε/2*H := (div_lt_iff₀ hp).mp h₁
  rw [Real.dist_eq,div_sub' hp.ne',abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  rw [mul_comm δ] at hs
  unfold H band at *
  linarith

theorem sieve_period (P : Finset ℕ) : periodic (rad P) (allowed P) := by
  intro u v he
  exact forall_congr' fun p => forall_congr' fun hp =>
    not_congr (he.dvd_iff (dvd_prod_of_mem (fun q : ℕ => q) hp))

theorem prior_density (hp : ∀ p ∈ P,Nat.Prime p) :
    (hits (rad P) (allowed P):ℝ)/rad P = sieveMass P := by
  induction P using Finset.induction_on with
  | empty => simp [rad,hits,allowed,sieveMass]
  | @insert p P h ih =>
    have hq := hp p (mem_insert_self _ _)
    have ht (q) (h : q ∈ P) := hp q (mem_insert_of_mem h)
    have hm : rad (insert p P)=p*rad P := prod_insert h
    have he (n) : allowed (insert p P) n ↔ ¬p ∣ n ∧ allowed P n := by simp [allowed]
    have hc : p.Coprime (rad P) :=
      Nat.coprime_prod_right_iff.mpr (fun q hq' =>
        (Nat.coprime_primes hq (ht q hq')).mpr (fun e => h (e ▸ hq')))
    have hh := hits_split p (fun _ => True) (fun n => p∣n)
    have hu : hits p (fun n => p∣n)=1 := by simpa using hits_single hq.pos 0
    simp only [true_and,hu,show hits p (fun _ => True)=p by simp [hits]] at hh
    have hi : (hits p (fun n => ¬p ∣ n):ℝ)/p=1-1/(p:ℝ) := by
      have ht := congrArg (Nat.cast (R:=ℝ)) hh
      push_cast at ht
      have := hq.pos
      field_simp
      linarith
    rw [hm,hits_iff he,hits_crt hq.pos (rad_pos ht) hc
      (show periodic p (fun n => ¬p∣n) from fun _ _ h => not_congr (h.dvd_iff (dvd_refl _)))
      (sieve_period P),Nat.cast_mul,Nat.cast_mul,mul_div_mul_comm,ih ht,hi]
    unfold sieveMass
    rw [prod_insert h]

/-- Lemma 7.1. The product is at least a third, uniformly in P and b. -/
theorem squarefree_windows (hp : ∀ p ∈ P,Nat.Prime p) (hb : 0<b) (hw : widening l v) :
    1/3 ≤ conditional P b ∧
    Tendsto (fun n => hcount (admitted P b) ⌊l n⌋₊ ⌊v n⌋₊ /
      hcount (allowed P) ⌊l n⌋₊ ⌊v n⌋₊) atTop (𝓝 (conditional P b)) := by
  refine ⟨conditional_lower _ _,?_⟩
  have he := periodic_limit (rad_pos hp) (sieve_period P)
  rw [prior_density hp] at he
  have ht := (window_transfer hw (natural_shift hp hb)).div (window_transfer hw
    (Q:=allowed P) he) (sieveMass_pos hp).ne'
  rw [mul_div_cancel_left₀ _ (sieveMass_pos hp).ne'] at ht
  apply ht.congr'
  filter_upwards [(band_diverges hw).eventually (eventually_gt_atTop 0)] with n hn
  exact div_div_div_cancel_right₀ hn.ne' _ _

end
end ShiftedCofactor
end
