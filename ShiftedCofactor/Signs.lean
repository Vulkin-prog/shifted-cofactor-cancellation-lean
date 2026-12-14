module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Decoder

/-! # The two prediction conclusions and the sparse endpoint -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

variable {U V : ℝ} {Z : ℕ → ℂ} {Q : ℕ → Prop}
variable {d₀ l v : ℕ → ℝ} {K : ℕ → ℕ}
open ArithmeticFunction

theorem lambda_support (hb : 0<b) : supportedLabel (lambdaLabel b) (fun _ => True) := by
  intro n
  rw [lambdaLabel,liouville_apply (by omega : n+b≠0)]
  simp

theorem mu_support (b : ℕ) : supportedLabel (muLabel b) (fun n => Squarefree (n+b)) := by
  intro n
  unfold muLabel
  by_cases he : Squarefree (n+b)
  · rw [moebius_apply_of_squarefree he]
    simp [he]
  rw [moebius_eq_zero_of_not_squarefree he]
  simp [he]

theorem labels_lower (hz : supportedLabel Z Q)
    (hu : ∀ n,Squarefree (n+b) → Q n) (hp : 0<normalizer D U V k) :
    weightPairs (successful D k b (band U V))/normalizer D U V k ≤ optimum D U V k Z := by
  apply le_trans _ (maximum_bounds hz hp).1
  apply div_le_div_of_nonneg_right _ hp.le
  apply sum_le_sum_of_subset_of_nonneg
  · intro t h
    obtain ⟨ha,hb,hc⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨ha,hb,hu _ hc⟩
  intros;positivity

theorem support_defect (hz : supportedLabel Z Q) (hp : 0<normalizer D U V k) :
    hcount Q ⌊U⌋₊ ⌊V⌋₊/harmonicMass (band U V)-risk D U V k ≤ optimum D U V k Z := by
  have hu : layer D k ×ˢ {m ∈ band U V | Q m} ⊆
      recognized D k (band U V) Q ∪ ambiguous D k (band U V) := by
    intro t h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨hc,hd⟩ := mem_filter.mp hb
    by_cases he : rival D k t.1 t.2
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hc⟩,he⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hc⟩,he,hd⟩)
  have ht := pair_union hu
  rw [pair_product] at ht
  have hh : 0<harmonicMass (layer D k) := pos_of_mul_pos_left hp (harmonic_nonneg _)
  apply le_trans _ (maximum_bounds hz hp).1
  rw [← mul_div_mul_left _ _ hh.ne',risk,normalizer,← sub_div]
  exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr ht) hp.le

theorem sparse_label (he : experiment d₀ l v K 0) (hz : supportedLabel Z Q)
    (hv : Tendsto (fun i => hcount Q ⌊l i⌋₊ ⌊v i⌋₊/harmonicMass (band (l i) (v i)))
      atTop (𝓝 X)) :
    Tendsto (fun i => optimum (d₀ i) (l i) (v i) (K i) Z) atTop (𝓝 X) := by
  obtain ⟨hp,ht⟩ := sparse_recovery he
  have hy := hv.sub ht
  rw [sub_zero] at hy
  exact hy.squeeze' hv (hp.mono fun _ h => support_defect hz h)
    (hp.mono fun _ h => (maximum_bounds hz h).2)

/-- A common positive correlation bound for both shifted signs.
The layer ratio may be zero, and no cofactor-window regime is imposed. -/
theorem positive_signs (he : experiment d₀ l v K r)
    (hr : 0≤r) (hr' : r<1) (hj : J r<1) (hb : 0<b) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ i in atTop,
      δ ≤ optimum (d₀ i) (l i) (v i) (K i) (lambdaLabel b) ∧
      δ ≤ optimum (d₀ i) (l i) (v i) (K i) (muLabel b) := by
  obtain ⟨δ,hδ,ht⟩ := positive_recovery he hr hr' hj hb
  refine ⟨δ,hδ,?_⟩
  filter_upwards [ht] with i h
  have hh := (le_div_iff₀ h.1).mpr h.2
  exact ⟨hh.trans (labels_lower (lambda_support hb) (fun _ _ => trivial) h.1),
    hh.trans (labels_lower (mu_support _) (fun _ h => h) h.1)⟩

/-- Exact optimal sparse limits of Theorem 1.2(3), including optimization
over all complex product tests of modulus at most one. -/
theorem sparse_signs (he : experiment d₀ l v K 0) (hb : 0<b) :
    Tendsto (fun i => optimum (d₀ i) (l i) (v i) (K i) (lambdaLabel b)) atTop (𝓝 1) ∧
    Tendsto (fun i => optimum (d₀ i) (l i) (v i) (K i) (muLabel b)) atTop (𝓝 (6/π^2)) := by
  refine ⟨sparse_label he (lambda_support hb) ?_,
    sparse_label he (mu_support b) (squarefree_full hb he.2.1)⟩
  apply (tendsto_const_nhds (x:=(1:ℝ))).congr'
  filter_upwards [(band_diverges he.2.1).eventually (eventually_gt_atTop 0)] with i hi
  simp only [hcount,filter_true]
  exact (div_self hi.ne').symm

end
end ShiftedCofactor
end
