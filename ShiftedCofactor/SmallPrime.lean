module

public import ShiftedCofactor.SparseTail

/-! # The probability of seeing a fixed prime on a sparse layer -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

theorem reduced_coefficient (hs : 0<supply D) (ha : a<k) (hk : k≤supply D)
    (hd : 1<D) (hx : 1≤log D) :
    harmonicMass (packet ⌊2*D⌋₊ a) ≤
    exp 46*(k/supply D)*coefficient (supply D) k := by
  cases k with
  | zero => omega
  | succ k =>
    have ht : (k:ℝ) ≤ supply D := (Nat.cast_le.mpr (Nat.le_succ k)).trans hk
    have he := tilted_layer (t:=1) reciprocal_mild hs (by rwa [one_mul] : (k:ℝ) ≤ 1*supply D)
      (by norm_num : (0:ℝ)≤46) (primeSupply hd hx) ht (Nat.le_of_lt_succ ha)
    rw [one_mul] at he
    apply he.trans_eq
    rw [Nat.cast_succ,mul_assoc,div_mul_eq_mul_div,coefficient_step,mul_div_cancel_left₀ _ hs.ne']

theorem almost_rough (hc : margin r η c) (hd : fit D r η k) (hp : p.Prime)
    (hw : (p:ℝ)^2 ≤ D) (ht : ∀ n ∈ F,n ∈ layer D (k+1) ∧ p ∣ n) :
    harmonicMass F ≤ (1/(p:ℝ))*(2*front*(k/supply D))*harmonicMass (layer D (k+1)) := by
  have hp' : (1:ℝ)<p := Nat.one_lt_cast.mpr hp.one_lt
  have hp₀ := zero_lt_one.trans hp'
  have hr := (parameters hc).2.2
  have hM := layer_pos hd
  obtain ⟨hd,hx,hs,hk,_,hl,_⟩ := hd
  have hk' := hk.trans (mul_le_of_le_one_left hs.le hr)
  let G := F.image (· / p)
  have hD : 1<D/p := (one_lt_div hp₀).mpr (by nlinarith)
  have hu (m) (h : m ∈ G) : inside (D/p) m ∧ (m:ℝ)≤2*D ∧ order m=k := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb⟩ := ht n hn
    obtain ⟨hc,hf,hg⟩ := (in_layer hd).mp ha
    have he : (↑(n/p:ℕ):ℝ)*p=n := by exact_mod_cast Nat.div_mul_cancel hb
    have hv : 0<n := Nat.cast_pos.mp ((zero_lt_one.trans hd).trans hc)
    have hm : 0<n/p := Nat.div_pos (Nat.le_of_dvd hv hb) hp.pos
    have ho := congrArg order (Nat.div_mul_cancel hb)
    rw [order_mul hm hp.pos,order_prime hp,hg] at ho
    refine ⟨?_,(Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hf,by omega⟩
    rw [inside,← mul_div_assoc,div_lt_iff₀ hp₀,le_div_iff₀ hp₀,he]
    exact ⟨hc,hf⟩
  let B := exp 46*(k/supply D)*coefficient (supply D) k
  have hB : 0≤B := mul_nonneg (by positivity) (coefficient_pos hs _).le
  have hb : envelope G reciprocal B := by
    intro H j hH
    rcases H.eq_empty_or_nonempty with h|⟨u,hu'⟩
    · simpa [h] using hB
    obtain ⟨_,v,hv,_,ho⟩ := hH u hu'
    have ha : k-(j+1)<k := by have := (hu v hv).2.2;omega
    apply le_trans _ (reduced_coefficient hs ha hk' hd hx)
    apply hm_subset
    intro m hm
    obtain ⟨hm,n,hn,hv,he⟩ := hH m hm
    obtain ⟨h₁,h₂,h₃⟩ := hu n hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hm,(Nat.le_of_dvd
      (inside_pos (zero_lt_one.trans hD) h₁) hv).trans (Nat.le_floor h₂)⟩,by omega⟩
  have hm := mean_bound (zero_lt_one.trans hD) (fun m h => (hu m h).1)
    reciprocal_mild hB hb
  have he : log D ≤ 2*log (D/p) := by
    have h := log_le_log (pow_pos hp₀ 2) hw
    rw [log_pow] at h
    rw [log_div (by linarith) hp₀.ne']
    norm_num at h;linarith
  have hy : log D*harmonicMass G ≤ 2*(12*charge*B) :=
    (mul_le_mul_of_nonneg_right he (harmonic_nonneg _)).trans (by
      rw [mul_assoc];exact mul_le_mul_of_nonneg_left hm (by norm_num))
  have hz := mul_le_mul (exp_le_exp.mpr (show (46:ℝ)≤60 by norm_num))
    hl (coefficient_pos hs _).le (exp_pos _).le
  have hf := charge_pos
  rw [divide_harmonic hp.pos (fun _ h => (ht _ h).2),mul_assoc (1/(p:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_of_mul_le_mul_left _ (log_pos hd)
  unfold B at hy
  unfold front
  change log D*harmonicMass G ≤ _
  linarith only [hy,mul_le_mul_of_nonneg_left hz
    (show (0:ℝ) ≤ charge*(k/supply D) by positivity)]

theorem rough_failure (hc : margin r η c) (hd : fit D r η k)
    (hw : (2*exp (exp (h:ℝ)))^2 ≤ D)
    (ht : ∀ n ∈ F,n ∈ layer D (k+1) ∧ ¬rough n h) :
    harmonicMass F ≤ harmonicMass (barred h)*(2*front*(k/supply D))*
      harmonicMass (layer D (k+1)) := by
  have he (n) (hn : n ∈ F) : ∃ p ∈ barred h,p∣n := by
    have hh := (ht _ hn).2
    rw [rough_iff,allowed] at hh
    push Not at hh
    exact hh
  choose! g hg hg' using he
  unfold harmonicMass
  rw [← sum_fiberwise_of_maps_to hg,sum_mul,sum_mul]
  apply sum_le_sum
  intro p hp
  have hv := (Nat.mem_primesLE.mp hp).1
  have hl := (Nat.le_floor_iff (by positivity)).mp hv
  apply almost_rough hc hd (barred_prime _ hp) ((pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2).trans hw)
  intro n hn
  obtain ⟨hm,hr⟩ := mem_filter.mp hn
  exact ⟨(ht _ hm).1,hr ▸ hg' _ hm⟩

end
end ShiftedCofactor
end
