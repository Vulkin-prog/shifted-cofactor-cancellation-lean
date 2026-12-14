module

public import ShiftedCofactor.Supply

/-! # A uniform lower bound without Sathe–Selberg -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

/-- Prime interval used for the last factor. -/
def bigPrimes (X : ℝ) := ⌊2*X⌋₊.primesLE \ ⌊X⌋₊.primesLE

theorem big_mem (hx : 0<X) (hp : p ∈ bigPrimes X) :
    Nat.Prime p ∧ X<p ∧ (p:ℝ) ≤ 2*X := by
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hp
  obtain ⟨hz,hq⟩ := Nat.mem_primesLE.mp hy
  exact ⟨hq,(Nat.floor_lt hx.le).mp (lt_of_not_ge fun h =>
    hn (Nat.mem_primesLE.mpr ⟨h,hq⟩)),(Nat.le_floor_iff (by positivity)).mp hz⟩

/-- Only a lower bound well away from the asymptotic constant is needed. -/
theorem many_big : ∀ᶠ X : ℝ in atTop, 1/4 ≤ ∑ p ∈ bigPrimes X,weight p := by
  have ht := Chebyshev.tendsto_theta_div_atTop
  have hv := ht.comp (tendsto_id.atTop_mul_const (show (0:ℝ)<2 by norm_num))
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds
      (show (1:ℝ)<11/10 by norm_num)),hv.eventually (lt_mem_nhds
      (show (9:ℝ)/10<1 by norm_num))] with X hx h₁ h₂
  change Chebyshev.theta X / X < 11/10 at h₁
  change 9/10 < Chebyshev.theta (X*2) / (X*2) at h₂
  rw [mul_comm X] at h₂
  have he : (∑ p ∈ bigPrimes X,log p)=Chebyshev.theta (2*X)-Chebyshev.theta X := by
    simp only [bigPrimes,sum_sdiff_eq_sub (Nat.primesLE_mono
      (Nat.floor_mono (show X≤2*X by linarith))),← Chebyshev.theta_eq_sum_primesLE_log,
      ← Chebyshev.theta_eq_theta_coe_floor]
  apply le_of_mul_le_mul_left _ (show 0<2*X by positivity)
  rw [mul_sum]
  apply le_trans (b:=∑ p ∈ bigPrimes X,log p)
  · rw [he];linarith [(div_lt_iff₀ hx).mp h₁,(lt_div_iff₀ (by positivity)).mp h₂]
  apply sum_le_sum
  intro p h
  obtain ⟨hq,_,ha⟩ := big_mem hx h
  apply le_trans _ (mul_le_mul_of_nonneg_right ha (weight_nonneg p))
  rw [weight,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne_zero)]

theorem assemble (hd : 1<D) (hx : 4≤log D)
    (hw : ∀ X ≥ exp (log D/2), 1/4 ≤ ∑ p ∈ bigPrimes X,weight p) :
    harmonicMass (packet ⌊exp (log D/2)⌋₊ k) ≤
      8*log D*harmonicMass (layer D (k+1)) := by
  let X := exp (log D/2)
  let T := packet ⌊X⌋₊ k
  let U (n : ℕ) := bigPrimes (D/n)
  have hX : X*X=D := by unfold X;rw [← exp_add,add_halves,exp_log (by linarith)]
  have hp (n) (h : n ∈ T) :
      0<n ∧ (n:ℝ) ≤ X ∧ X ≤ D/n ∧ order n=k := by
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    obtain ⟨hc,hd'⟩ := mem_Ioc.mp ha
    have hh := (Nat.le_floor_iff (exp_pos _).le).mp hd'
    exact ⟨hc,hh,(le_div_iff₀ (Nat.cast_pos.mpr hc)).mpr
      ((mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans_eq hX),hb⟩
  have hq (n) (h : n ∈ T) (p) (h' : p ∈ U n) :
      p.Prime ∧ X<p ∧ n*p ∈ layer D (k+1) ∧ log p ≤ 2*log D := by
    obtain ⟨hn,_,hn',ho⟩ := hp n h
    have hn₀ : (0:ℝ)<n := Nat.cast_pos.mpr hn
    obtain ⟨ha,hb,hc⟩ := big_mem ((exp_pos _).trans_le hn') h'
    rw [← mul_div_assoc,le_div_iff₀ hn₀] at hc
    have hp' : (0:ℝ)<p := Nat.cast_pos.mpr ha.pos
    refine ⟨ha,hn'.trans_lt hb,(in_layer hd).mpr ?_,?_⟩
    · rw [Nat.cast_mul,order_mul hn ha.pos,order_prime ha,ho]
      exact ⟨by linarith [(div_lt_iff₀ hn₀).mp hb],by linarith,rfl⟩
    have ha' := log_le_log hp'
      ((le_mul_of_one_le_right hp'.le (Nat.one_le_cast.mpr hn)).trans hc)
    rw [log_mul (by norm_num) (by linarith)] at ha'
    linarith [log_two_lt_d9]
  have hi : Set.InjOn (fun t : Σ _ : ℕ, ℕ => t.1*t.2) ↑(T.sigma U) := by
    rintro ⟨a,p⟩ ha ⟨b,q⟩ hb he
    obtain ⟨ha₀,ha₁⟩ := mem_sigma.mp ha
    obtain ⟨hb₀,hb₁⟩ := mem_sigma.mp hb
    obtain ⟨hpp,hpn,_⟩ := hq _ ha₀ _ ha₁
    have hqp := (hq _ hb₀ _ hb₁).1
    change a*p=b*q at he
    have hb' := hp b hb₀
    have hpd : p ∣ b*q := he ▸ Nat.dvd_mul_left p a
    have he' : p=q := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp
      ((hpp.dvd_mul.mp hpd).resolve_left fun h => (not_le.mpr hpn)
        ((Nat.cast_le.mpr (Nat.le_of_dvd hb'.1 h)).trans hb'.2.1))
    subst q
    rw [Nat.eq_of_mul_eq_mul_right hpp.pos he]
  calc
    harmonicMass T ≤ ∑ n ∈ T, (1/(n:ℝ))*(4*∑ p ∈ U n,weight p) := by
      apply sum_le_sum
      intro n h
      apply le_mul_of_one_le_right (by positivity)
      unfold U
      linarith [hw _ (hp n h).2.2.1]
    _ = ∑ t ∈ T.sigma U, 1/(t.1:ℝ)*(4*weight t.2) := by
      rw [sum_sigma];simp_rw [mul_sum]
    _ ≤ _ := by
      unfold harmonicMass
      rw [mul_sum]
      apply sum_le_sum_of_injOn _ hi
      · intro a h
        obtain ⟨⟨n,p⟩,hz,rfl⟩ := mem_image.mp h
        obtain ⟨hn,hp⟩ := mem_sigma.mp hz
        exact (hq _ hn _ hp).2.2.1
      · rintro ⟨n,p⟩ h
        obtain ⟨hn,hp'⟩ := mem_sigma.mp h
        have ht := (hq _ hn _ hp').2.2.2
        have h₁ := (hq _ hn _ hp').1.pos
        have h₂ := (hp _ hn).1
        dsimp only
        rw [weight,Nat.cast_mul]
        field_simp
        linarith
      intro n _ _
      have := log_pos hd
      positivity

/-- Uniform lower estimate in all subcritical layers. Only the weak
prime number theorem for an ordinary dyad is used. -/
theorem layer_lower : ∀ᶠ D : ℝ in atTop, ∀ k : ℕ, k ≤ supply D →
    coefficient (supply D) k ≤ 16*log D*harmonicMass (layer D (k+1)) := by
  obtain ⟨x,hx⟩ := eventually_atTop.mp many_big
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 4),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_gt_atTop 25),
    (tendsto_exp_atTop.comp (tendsto_log_atTop.atTop_div_const (by norm_num : (0:ℝ)<2))).eventually
      (eventually_ge_atTop x)] with D hd hl hh he
  intro k hk
  change log (log D)>25 at hh
  have hs : 0<supply D := by linarith [supply_lower hd]
  linarith [packet_lower hd hl hs hk,
    assemble (k:=k) hd hl (fun X h => hx X (le_trans he h))]

end
end ShiftedCofactor
end
