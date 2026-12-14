module

public import ShiftedCofactor.Eligible

/-! # Recovery throughout the subcritical interval -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

variable {U V δ R : ℝ}

/-- Joint recovery on a single pair of unrelated dyads. It suffices
that the order be below a bound strictly above the supplied ratio r. -/
theorem dyadic_recovery (hc : margin r η c) (hb : 0<b) :
    ∃ δ R : ℝ, 0<δ ∧ 1<R ∧ ∀ D A : ℝ, R≤D → R≤A → ∀ k : ℕ,
      (k:ℝ)+1 ≤ (r+η/4)*log (log D) →
      0<harmonicMass (layer D (k+1)) ∧
      δ*harmonicMass (layer D (k+1))*harmonicMass (band A (2*A)) ≤
        weightPairs (successful D (k+1) b (band A (2*A))) := by
  obtain ⟨x,R,hr⟩ := (uniform_collisions hc (by norm_num : (0:ℝ)<1/24)).exists
  let h := 2*x+4
  obtain ⟨S,hs⟩ := eventually_atTop.mp (many_eligible h hb)
  have hp := rho_pos h
  refine ⟨rho h/48,max 2 (max R S),by positivity,lt_max_of_lt_left (by norm_num),?_⟩
  intro D A hd ha k hk
  obtain ⟨ha₀,ha'⟩ := max_le_iff.mp ha
  obtain ⟨ha',hs'⟩ := max_le_iff.mp ha'
  have hd' := (max_le_iff.mp (max_le_iff.mp hd).2).1
  obtain ⟨hl,ht⟩ := hr D A hd' ha' k hk
  refine ⟨hl,?_⟩
  let T := {t ∈ layer D (k+1) ×ˢ sieved A h | rival D (k+1) t.1 t.2}
  have hT := ht T (by
    intro t ht
    obtain ⟨hm,hv⟩ := mem_filter.mp ht
    obtain ⟨hl,hs⟩ := mem_product.mp hm
    exact ⟨hl,hs,hv⟩)
  have hm := pair_union (success_product D A h b (k+1))
  rw [pair_product] at hm
  have he := mul_le_mul_of_nonneg_left (hs _ hs') hl.le
  have hw : harmonicMass (band A (2*A))≤2 := by
    have hh := (abs_le.mp (width_estimate (U:=A) (V:=2*A) (by linarith) (by linarith))).2
    rw [mul_div_cancel_right₀ _ (by linarith : A≠0)] at hh
    linarith [log_two_lt_d9]
  apply le_trans (mul_le_mul_of_nonneg_left hw
    (show 0≤rho h/48*harmonicMass (layer D (k+1)) by positivity))
  unfold T h at *
  linarith

theorem success_add (D : ℝ) (k b : ℕ) (hu : U≤X) (hv : X≤V) :
    weightPairs (successful D k b (band U V)) =
    weightPairs (successful D k b (band U X))+weightPairs (successful D k b (band X V)) := by
  have he : band U V=band U X ∪ band X V :=
    (Ioc_union_Ioc_eq_Ioc (Nat.floor_mono hu) (Nat.floor_mono hv)).symm
  have hd : Disjoint (successful D k b (band U X)) (successful D k b (band X V)) := by
    rw [disjoint_left]
    intro t ht ht'
    have h₁ := (mem_Ioc.mp (mem_product.mp (mem_filter.mp ht).1).2).2
    have h₂ := (mem_Ioc.mp (mem_product.mp (mem_filter.mp ht').1).2).1
    exact h₂.not_ge h₁
  unfold successful at hd ⊢
  unfold weightPairs
  rw [he,product_union,filter_union,sum_union hd]

/-- Geometric tiling can lose only a bounded initial piece of harmonic
mass, even if the lower endpoint remains fixed. -/
theorem tile (hr : 1<R) (hd : 0≤δ) (hu : 1≤U) (hv : U≤V)
    (ht : ∀ A ≥ R,δ*harmonicMass (band A (2*A)) ≤
      weightPairs (successful D k b (band A (2*A)))) :
    δ*(harmonicMass (band U V)-(1+log (2*R))) ≤
      weightPairs (successful D k b (band U V)) := by
  induction h : ⌊V⌋₊ using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases he : V≤2*R*U
    · have hh := (abs_le.mp (width_estimate hu hv)).2
      have hp := zero_lt_one.trans_le hu
      have hl := log_le_log (div_pos (hp.trans_le hv) hp) ((div_le_iff₀ hp).mpr he)
      exact (mul_nonpos_of_nonneg_of_nonpos hd (by linarith)).trans
        (sum_nonneg fun _ _ => by positivity)
    have hA : R≤V/2 := by nlinarith [le_mul_of_one_le_right (show 0≤2*R by linarith) hu]
    have hB : U≤V/2 := by nlinarith [le_mul_of_one_le_left (show 0≤U by linarith) hr.le]
    have hm : ⌊V/2⌋₊<n := by
      rw [← h,Nat.floor_lt (by linarith)]
      linarith [Nat.lt_floor_add_one V]
    have hh := ih _ hm hB rfl
    have hy := ht _ hA
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)] at hy
    have hz : V/2≤V := by linarith
    rw [success_add D k b hB hz,← band_add hB hz]
    linarith

/-- Recovery and squarefreeness hold simultaneously with positive
probability on every widening harmonic window, uniformly below any
strictly subcritical upper ratio. No lower bound on the ratio is required. -/
theorem all_windows (hr : 0<r) (hr' : r<1) (hj : J r<1) (hb : 0<b) :
    ∃ ε δ R : ℝ, 0<ε ∧ 0<δ ∧ 1<R ∧
    ∀ D U V : ℝ, R≤D → 1≤U → U≤V → R≤log (V/U) →
    ∀ k : ℕ, 0<k → k ≤ (r+ε)*log (log D) →
      0<harmonicMass (layer D k)*harmonicMass (band U V) ∧
      δ*(harmonicMass (layer D k)*harmonicMass (band U V)) ≤
        weightPairs (successful D k b (band U V)) := by
  obtain ⟨η,c,hc⟩ := choose_margin hr hr' hj
  obtain ⟨δ,R,hδ,hR,ht⟩ := dyadic_recovery hc hb
  have he := hc.2.2.1
  refine ⟨η/4,δ/2,max R (3+2*log (2*R)),by positivity,by positivity,lt_max_of_lt_left hR,?_⟩
  intro D U V hd hu hv hl k hk hh
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.cast_succ] at hh
  have hd' := (max_le_iff.mp hd).1
  have hy := (ht D R hd' le_rfl k hh).1
  have h₁ := (max_le_iff.mp hl).2
  have h₂ := (abs_le.mp (width_estimate hu hv)).1
  have hw : 0<harmonicMass (band U V) := by
    linarith [log_pos (show 1<2*R by linarith)]
  refine ⟨mul_pos hy hw,?_⟩
  have hz := tile hR (mul_pos hδ hy).le hu hv (fun A ha => (ht D A hd' ha k hh).2)
  apply le_trans _ hz
  have hi := mul_le_mul_of_nonneg_left
    (show harmonicMass (band U V)/2 ≤ harmonicMass (band U V)-(1+log (2*R)) by linarith)
    (mul_pos hδ hy).le
  linarith

end
end ShiftedCofactor
end
