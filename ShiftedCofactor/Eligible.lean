module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Windows
public import ShiftedCofactor.Uniform

/-! # A positive mass of cofactor choices on each large dyad -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

variable {Q : ℕ → Prop} {δ : ℝ}

theorem hit_difference (hab : a≤b) (Q : ℕ → Prop) :
    hits (b+1) Q = hits (a+1) Q + #{m ∈ Ioc a b | Q m} := by
  have he : range (b+1) = range (a+1) ∪ Ioc a b := by
    ext m
    rw [mem_range,mem_union,mem_range,mem_Ioc]
    omega
  have hd : Disjoint {m ∈ range (a+1) | Q m} {m ∈ Ioc a b | Q m} := by
    apply disjoint_left.mpr
    intro m h₁ h₂
    have ha := mem_range.mp (mem_filter.mp h₁).1
    have hb := (mem_Ioc.mp (mem_filter.mp h₂).1).1
    omega
  rw [hits,hits,he,filter_union,card_union_of_disjoint hd]

theorem dyadic_frequency (ht : Tendsto (frequency Q) atTop (𝓝 δ)) (hd : 0<δ) :
    ∀ᶠ A : ℝ in atTop, δ/4 ≤ hcount Q ⌊A⌋₊ ⌊2*A⌋₊ := by
  obtain ⟨C,hc,hh⟩ := discrepancy_bound ht (show 0<δ/12 by positivity)
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop (4*(δ+2*C)/δ)]
    with A ha he
  let F := {m ∈ band A (2*A) | Q m}
  have hA := zero_lt_one.trans ha
  have hm : (hits (⌊2*A⌋₊+1) Q:ℝ)=(hits (⌊A⌋₊+1) Q:ℝ)+F.card := by
    exact_mod_cast hit_difference (Nat.floor_mono (show A≤2*A by linarith)) Q
  have hi := (abs_le.mp (hh ⌊2*A⌋₊)).1
  have hj := (abs_le.mp (hh ⌊A⌋₊)).2
  unfold discrepancy at hi hj
  have hl : δ*A/2 ≤ (F.card:ℝ) := by
    have hn := mul_le_mul_of_nonneg_left (Nat.floor_le hA.le) hd.le
    have hn' := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (2*A)).le hd.le
    linarith [(div_le_iff₀ hd).mp he]
  have hs : (F.card:ℝ)*(1/(2*A)) ≤ harmonicMass F := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro m h
    obtain ⟨hm,hm'⟩ := mem_Ioc.mp (mem_filter.mp h).1
    have hp : (0:ℝ)<m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hm)
    exact div_le_div_of_nonneg_left zero_le_one hp
      ((Nat.le_floor_iff (by positivity)).mp hm')
  apply le_trans _ hs
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  linarith

/-- All cofactors in a dyad passing both restrictions. -/
def eligible (A : ℝ) (h b : ℕ) :=
  {m ∈ band A (2*A) | admitted (barred h) b m}

/-- The same bound, including squarefreeness, on single dyads. -/
theorem many_eligible (h : ℕ) (hb : 0<b) :
    ∀ᶠ A : ℝ in atTop,rho h/12 ≤ harmonicMass (eligible A h b) := by
  have hi := natural_shift (P:=barred h) (fun _ hp => barred_prime _ hp) hb
  have he := conditional_lower (barred h) b
  have hp := rho_pos h
  have ht : 0<rho h*conditional (barred h) b :=
    mul_pos hp (lt_of_lt_of_le (by norm_num) he)
  filter_upwards [dyadic_frequency hi ht] with A ha
  exact le_trans (by linarith [mul_le_mul_of_nonneg_left he hp.le] :
    rho h/12 ≤ rho h*conditional (barred h) b/4) ha

theorem success_product (D A : ℝ) (h : ℕ) (b k : ℕ) :
    layer D k ×ˢ eligible A h b ⊆ successful D k b (band A (2*A)) ∪
      {t ∈ layer D k ×ˢ sieved A h | rival D k t.1 t.2} := by
  intro t ht
  obtain ⟨hd,ha⟩ := mem_product.mp ht
  obtain ⟨hm,hr,hs⟩ := mem_filter.mp ha
  by_cases hc : rival D k t.1 t.2
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr
      ⟨hd,mem_filter.mpr ⟨hm,rough_iff.mpr hr⟩⟩,hc⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hd,hm⟩,hc,hs⟩)

end
end ShiftedCofactor
end
