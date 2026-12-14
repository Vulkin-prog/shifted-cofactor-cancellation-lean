module

public import ShiftedCofactor.Threshold

/-! # Conditional probability bounds from uniform dyadic bounds -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}


variable {U V R δ : ℝ} {Q W : ℕ → Prop} {l v : ℕ → ℝ}

theorem hcount_add (Q : ℕ → Prop) (hu : U≤X) (hv : X≤V) :
    hcount Q ⌊U⌋₊ ⌊V⌋₊ = hcount Q ⌊U⌋₊ ⌊X⌋₊+hcount Q ⌊X⌋₊ ⌊V⌋₊ := by
  have hd : Disjoint {n ∈ band U X | Q n} {n ∈ band X V | Q n} := by
    apply disjoint_left.mpr
    exact fun _ h h' => (mem_Ioc.mp (mem_filter.mp h').1).1.not_ge
      (mem_Ioc.mp (mem_filter.mp h).1).2
  unfold band at hd
  unfold hcount harmonicMass
  rw [← sum_union hd,← filter_union,Ioc_union_Ioc_eq_Ioc (Nat.floor_mono hu) (Nat.floor_mono hv)]

theorem tile_upper (hr : 1<R) (hd : 0≤δ) (hu : 1≤U) (hv : U≤V)
    (ht : ∀ A ≥ R,hcount W ⌊A⌋₊ ⌊2*A⌋₊ ≤ δ*hcount Q ⌊A⌋₊ ⌊2*A⌋₊) :
    hcount W ⌊U⌋₊ ⌊V⌋₊ ≤ δ*hcount Q ⌊U⌋₊ ⌊V⌋₊+(1+log (2*R)) := by
  induction h : ⌊V⌋₊ using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    rw [← h]
    by_cases he : V≤2*R*U
    · have hh := (abs_le.mp (width_estimate hu hv)).2
      have hp := zero_lt_one.trans_le hu
      have hl := log_le_log (div_pos (hp.trans_le hv) hp) ((div_le_iff₀ hp).mpr he)
      exact (hm_subset (filter_subset W (band U V))).trans
        ((show harmonicMass (band U V) ≤ 1+log (2*R) by linarith).trans
        (le_add_of_nonneg_left (mul_nonneg hd (harmonic_nonneg _))))
    have hA : R≤V/2 := by nlinarith [le_mul_of_one_le_right (show 0≤2*R by linarith) hu]
    have hB : U≤V/2 := by nlinarith [le_mul_of_one_le_left (show 0≤U by linarith) hr.le]
    have hm : ⌊V/2⌋₊<n := by
      rw [← h,Nat.floor_lt (by linarith)]
      linarith [Nat.lt_floor_add_one V]
    have hh := ih _ hm hB rfl
    have hy := ht _ hA
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)] at hy
    have hz : V/2≤V := by linarith
    rw [hcount_add Q hB hz,hcount_add W hB hz]
    linarith

theorem conditional_tile (hw : widening l v) (hf : Tendsto (frequency Q) atTop (𝓝 B))
    (hb : 0<B) (hd : 0<δ)
    (ht : ∀ᶠ A : ℝ in atTop, hcount W ⌊A⌋₊ ⌊2*A⌋₊ ≤ δ*B) :
    ∀ᶠ i in atTop, 0<hcount Q ⌊l i⌋₊ ⌊v i⌋₊ ∧
      hcount W ⌊l i⌋₊ ⌊v i⌋₊ ≤ 8*δ*hcount Q ⌊l i⌋₊ ⌊v i⌋₊ := by
  obtain ⟨R,hr⟩ := eventually_atTop.mp ((eventually_gt_atTop 1).and
    (ht.and (dyadic_frequency hf hb)))
  have he := (hr R le_rfl).1
  have hs (A) (ha : R≤A) : hcount W ⌊A⌋₊ ⌊2*A⌋₊ ≤ 4*δ*hcount Q ⌊A⌋₊ ⌊2*A⌋₊ := by
    refine (hr A ha).2.1.trans ?_
    linarith [mul_le_mul_of_nonneg_left (hr A ha).2.2 hd.le]
  have hh := window_transfer hw hf
  have hv := hh.pos_mul_atTop hb (band_diverges hw)
  have hv' : Tendsto (fun i => hcount Q ⌊l i⌋₊ ⌊v i⌋₊) atTop atTop := by
    apply hv.congr'
    filter_upwards [(band_diverges hw).eventually (eventually_gt_atTop 0)] with i h
    exact div_mul_cancel₀ _ h.ne'
  filter_upwards [hw.1,hv'.eventually (eventually_gt_atTop 0),
    (hv'.const_mul_atTop (show 0<4*δ by positivity)).eventually (eventually_ge_atTop
      (1+log (2*R)))] with i hi hp hm
  refine ⟨hp,(tile_upper he (by positivity) hi.1 hi.2 hs).trans ?_⟩
  linarith

end
end ShiftedCofactor
end
