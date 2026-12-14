module

public import ShiftedCofactor.ProfileTile

/-! # Uniform all-scale bounds for every fixed sieve -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}


variable {d₀ l v : ℕ → ℝ} {K : ℕ → ℕ}

/-- Failure at any scale from h onwards, with a weak inequality. -/
def highCount (r η : ℝ) (h n : ℕ) : Prop :=
  ∃ j ≥ h,(r+η)*j ≤ level n (ceilingAt j)

theorem d_profiles (he : experiment d₀ l v K r) (hr : 0≤r)
    (ht : 0<t) (ht' : t<1) (hb : r+t/2≤1) (hu : t≤η) :
    ∀ᶠ i in atTop, ∀ h : ℕ, 0<harmonicMass (layer (d₀ i) (K i)) ∧
      harmonicMass {n ∈ layer (d₀ i) (K i) | highCount r η h n} ≤
      front*exp (-(perturb t)^2*h)*(1-exp (-(perturb t)^2))⁻¹*
        harmonicMass (layer (d₀ i) (K i)) := by
  filter_upwards [he.1.eventually (fits_any hr ht hb),he.2.2.1,
    order_eventually he (show r<r+t/4 by linarith)] with i h h' h₁
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h'.ne'
  rw [hk,Nat.cast_succ] at h₁
  have hh := h k h₁
  have hz := layer_pos hh
  obtain ⟨hd,hl,hs,hm,_,hv,_⟩ := hh
  intro j
  rw [hk]
  refine ⟨hz,profile_all ht hz.le (r:=r) (fun i G hg =>
    d_profile ht ht' hr hb hd hl hs hm hv (fun _ hh => (mem_filter.mp (hg hh)).1)) ?_⟩
  intro n hn
  obtain ⟨s,hs,he⟩ := (mem_filter.mp hn).2
  exact ⟨s,hs,(mul_le_mul_of_nonneg_right (add_le_add_right hu r)
    (Nat.cast_nonneg s)).trans he⟩

theorem filtered_mem {Q : ℕ → Prop}
    (hh : n ∈ {n ∈ Ioc x y | Q n}) : n ∈ Ioc x y ∧ Q n :=
  mem_filter.mp hh

theorem m_profiles (hp : ∀ p ∈ P,Nat.Prime p)
    (ht : 0<t) (ht' : t<1) (hu : t≤η) (h : ℕ) :
    ∀ᶠ A : ℝ in atTop,
      hcount (fun n => allowed P n ∧ highCount 1 η h n) ⌊A⌋₊ ⌊2*A⌋₊ ≤
      front*exp (-(perturb t)^2*h)*(1-exp (-(perturb t)^2))⁻¹*sieveMass P := by
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop ((P.sup id : ℕ):ℝ)] with A ha hx hP
  have hs : P ⊆ ⌊2*A⌋₊.primesLE := by
    intro p h
    have hh : (p:ℝ)≤((P.sup id : ℕ):ℝ) := Nat.cast_le.mpr (le_sup (f:=id) h)
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (by linarith),hp _ h⟩
  refine profile_all ht (sieveMass_pos hp).le (r:=1) (fun i G hg =>
    filtered_profile ht ht' ha hx hs ?_) ?_
  · intro n hn
    obtain ⟨hh,hv,_⟩ := filtered_mem (hg hn)
    exact ⟨(band_mem (by linarith : 0<A) (by linarith : A≤2*A)).mp hh,hv⟩
  intro n hn
  obtain ⟨s,hs,he⟩ := (filtered_mem hn).2.2
  exact ⟨s,hs,(mul_le_mul_of_nonneg_right (add_le_add_right hu 1)
    (Nat.cast_nonneg s)).trans he⟩

/-- Lemma 5.1 with a weak comparison, any fixed exclusions (including
none), all starting scales and any layer limit less than one. -/
theorem profile_limits (he : experiment d₀ l v K r) (hr : 0≤r) (hr' : r<1)
    (ht : 0<η) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧
    (∀ᶠ i in atTop, ∀ h : ℕ, 0<harmonicMass (layer (d₀ i) (K i)) ∧
      harmonicMass {n ∈ layer (d₀ i) (K i) | highCount r η h n} ≤
        C*exp (-c*h)*harmonicMass (layer (d₀ i) (K i))) ∧
    ∀ (h : ℕ) (P : Finset ℕ), (∀ p ∈ P,Nat.Prime p) →
      ∀ᶠ i in atTop,0<hcount (allowed P) ⌊l i⌋₊ ⌊v i⌋₊ ∧
      hcount (fun n => allowed P n ∧ highCount 1 η h n) ⌊l i⌋₊ ⌊v i⌋₊ ≤
        C*exp (-c*h)*hcount (allowed P) ⌊l i⌋₊ ⌊v i⌋₊ := by
  let t := min η ((1-r)/2)
  have h₁ : 0<t := lt_min ht (by linarith)
  have h₂ : t≤η := min_le_left _ _
  have h₃ : t≤(1-r)/2 := min_le_right _ _
  have h₄ : t<1 := by linarith
  let c := (perturb t)^2
  let u := (1-exp (-c))⁻¹
  have hc : 0<c := by unfold c perturb;positivity
  have hu : 0<u := inv_pos.mpr (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))
  have hh := front_pos
  refine ⟨8*front*u,c,by positivity,hc,?_,?_⟩
  · filter_upwards [d_profiles he hr h₁ h₄ (by linarith) h₂] with i hi
    intro h
    obtain ⟨hp,hv⟩ := hi h
    refine ⟨hp,hv.trans (mul_le_mul_of_nonneg_right ?_ hp.le)⟩
    change front*exp (-c*h)*u ≤ _
    linarith [show 0<front*exp (-c*h)*u by positivity]
  intro h P hp
  have hf := periodic_limit (rad_pos hp) (sieve_period P)
  rw [prior_density hp] at hf
  have hd : 0 < front*exp (-c*h)*u := by positivity
  filter_upwards [conditional_tile he.2.1 hf (sieveMass_pos hp) hd
    (m_profiles hp h₁ h₄ h₂ h)] with i hi
  exact ⟨hi.1,hi.2.trans_eq (by ring)⟩


end
end ShiftedCofactor
end
