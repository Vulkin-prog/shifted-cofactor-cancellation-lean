module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.SmallPrime

/-! # Quantitative sparse collision probability -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

variable {U V : ℝ} {T : Finset (ℕ × ℕ)}

theorem pair_rows (H : ℕ → ℕ → Prop) :
    weightPairs {t ∈ F ×ˢ G | H t.1 t.2} =
    ∑ d ∈ F, (1/(d:ℝ))*harmonicMass {m ∈ G | H d m} := by
  rw [weightPairs,sum_filter,sum_product]
  apply sum_congr rfl
  intro d _
  rw [harmonicMass,sum_filter,mul_sum]
  apply sum_congr rfl
  intro m _
  split <;> ring

theorem residual_total (hc : margin (1/16) η c) (hd : 1<D)
    (ht : ∀ d ∈ F, d ∈ layer D k ∧ rough d h ∧ usual (1/16) η h d)
    (hu : 1≤U) (hv : U≤V) (hw : 1≤harmonicMass (band U V)) :
    weightPairs {t ∈ F ×ˢ band U V | rival D k t.1 t.2} ≤
      harmonicMass (layer D k)*(residualLoss h*harmonicMass (band U V)) := by
  have hp := front_pos
  have hi := harmonic_nonneg (band U V)
  have hr : 0 ≤ residualLoss h := by
    have : 0<1-exp (-(1:ℝ)/20) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
    unfold residualLoss
    positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (hm_subset (F:=F) (fun d h => (ht d h).1))
    (mul_nonneg hr hi))
  rw [pair_rows,harmonicMass,sum_mul]
  apply sum_le_sum
  intro d he
  obtain ⟨hy,hr,hh⟩ := ht _ he
  exact mul_le_mul_of_nonneg_left (conditioned_sparse hc hd hy hr hh hu hv hw
    (fun _ h => mem_filter.mp h)) (by positivity)

theorem risk_bound (hc : margin (1/16) η c) (hd : fit D (1/16) η k)
    (hw : (2*exp (exp (h:ℝ)))^2 ≤ D) (hx : 2*x+2≤h)
    (hu : 1≤U) (hv : U≤V) (hm : 1≤harmonicMass (band U V)) :
    risk D U V (k+1) ≤ discarded η h x+residualLoss h+
      harmonicMass (barred h)*(2*front*(k/supply D)) := by
  let L := layer D (k+1)
  let E := {n ∈ L | ¬usual (1/16) η h n}
  let H := {n ∈ L | ¬rough n h}
  let F := {n ∈ L | rough n h ∧ usual (1/16) η h n}
  let T := {t ∈ F ×ˢ band U V | rival D (k+1) t.1 t.2}
  have hh := rough_failure (F:=H) hc hd hw (fun _ h => mem_filter.mp h)
  have he := d_exceptions (F:=E) hc hd hx (fun _ h => (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2)
  have ht := residual_total (k:=k+1) (F:=F) (h:=h) hc hd.1
    (fun _ h => mem_filter.mp h) hu hv hm
  have hs : ambiguous D (k+1) (band U V) ⊆ ((H ∪ E) ×ˢ band U V) ∪ T := by
    intro t hmem
    obtain ⟨ha,hb⟩ := mem_filter.mp hmem
    obtain ⟨hc,hd⟩ := mem_product.mp ha
    by_cases hr : rough t.1 h ∧ usual (1/16) η h t.1
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨hc,hr⟩,hd⟩,hb⟩)
    apply mem_union_left
    apply mem_product.mpr
    refine ⟨?_,hd⟩
    by_cases h₁ : rough t.1 h
    · exact mem_union_right _ (mem_filter.mpr ⟨hc,fun h => hr ⟨h₁,h⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hc,h₁⟩)
  have ht' := pair_union hs
  rw [pair_product] at ht'
  rw [risk,div_le_iff₀ (mul_pos (layer_pos hd) (zero_lt_one.trans_le hm))]
  apply ht'.trans
  apply (add_le_add (mul_le_mul_of_nonneg_right
    ((hm_union (F:=H) (G:=E) (Subset.refl _)).trans (add_le_add hh he))
    (harmonic_nonneg _)) ht).trans_eq
  ring

theorem discarded_limit (ht : 0<η) :
    Tendsto (fun x : ℕ => discarded η (2*x+4) x) atTop (𝓝 0) := by
  have ha : 0<perturb η := by unfold perturb;positivity
  have hm := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp high_scale
  have hv := tendsto_exp_atBot.comp (hm.const_mul_atTop_of_neg (neg_neg_of_pos (sq_pos_of_pos ha)))
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ)≤6/7 by norm_num) (by norm_num)
  have he := ((hv.mul_const (1-exp (-(perturb η)^2))⁻¹).add
    (hg.const_mul 3)).const_mul front
  simpa only [discarded,Function.comp_def,zero_mul,mul_zero,add_zero] using he

end
end ShiftedCofactor
end
