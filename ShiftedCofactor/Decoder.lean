module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Basel

/-! # A product-only test for partially supported signs -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

open scoped ComplexConjugate
variable {U V : ℝ} {Z T : ℕ → ℂ} {Q : ℕ → Prop}

theorem decoder_bounded (hz : supportedLabel Z Q) : boundedTest (decoder D k Z) := by
  intro n
  unfold decoder
  split
  · rw [Complex.norm_conj,hz]
    split <;> norm_num
  simp

theorem uniqueness (hd : d ∈ layer D k) :
    (∃! x, x ∈ layer D k ∧ x∣d*m) ↔ ¬rival D k d m := by
  constructor
  · rintro h ⟨e,he,hv,hne⟩
    exact hne (h.unique ⟨he,hv⟩ ⟨hd,Nat.dvd_mul_right _ _⟩)
  intro hn
  exact ⟨d,⟨hd,Nat.dvd_mul_right _ _⟩,fun e he =>
    by_contra fun h => hn ⟨e,he.1,he.2,h⟩⟩

theorem decoded (hx : d ∈ layer D k) (hz : supportedLabel Z Q) :
    Z m*decoder D k Z (d*m) = if ¬rival D k d m ∧ Q m then 1 else 0 := by
  unfold decoder
  split
  · next h =>
    have he : h.exists.choose=d := h.unique h.exists.choose_spec ⟨hx,Nat.dvd_mul_right _ _⟩
    have hr := (uniqueness hx).mp h
    have hp := (mem_Ioc.mp (mem_filter.mp hx).1).1
    rw [he,Nat.mul_div_cancel_left _ (Nat.zero_lt_of_lt hp),Complex.mul_conj',hz]
    by_cases hm : Q m <;> simp [hr,hm]
  next h =>
    have hr := mt (uniqueness hx).mpr h
    simp [not_not.mp hr]

/-- Exact contribution of the explicit detector, with zero contribution
from every product outside the unique, supported part. -/
theorem decoder_value (hz : supportedLabel Z Q) :
    moment D k G Z (decoder D k Z) = (weightPairs (recognized D k G Q) : ℂ) := by
  rw [moment,weightPairs,recognized,sum_filter,Complex.ofReal_sum]
  apply sum_congr rfl
  intro t h
  rw [decoded (mem_product.mp h).1 hz]
  split <;> simp

theorem supported_bound (hz : supportedLabel Z Q) (ht : boundedTest T) :
    ‖moment D k G Z T‖ ≤ harmonicMass (layer D k)*harmonicMass {n ∈ G | Q n} := by
  rw [← pair_product]
  have he : layer D k ×ˢ {n ∈ G | Q n} = {t ∈ layer D k ×ˢ G | Q t.2} := by
    ext; simp [and_assoc]
  rw [he,weightPairs,sum_filter,moment]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro t _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    norm_mul,hz]
  split
  · rw [one_mul]
    exact mul_le_of_le_one_right (by positivity) (ht _)
  simp

theorem maximum_bounds (hz : supportedLabel Z Q)
    (hp : 0<normalizer D U V k) :
    weightPairs (recognized D k (band U V) Q)/normalizer D U V k ≤ optimum D U V k Z ∧
    optimum D U V k Z ≤ hcount Q ⌊U⌋₊ ⌊V⌋₊/harmonicMass (band U V) := by
  let S := {a : ℝ | ∃ T, boundedTest T ∧
    ‖moment D k (band U V) Z T‖/normalizer D U V k=a}
  have he : weightPairs (recognized D k (band U V) Q)/normalizer D U V k ∈ S := by
    refine ⟨decoder D k Z,decoder_bounded hz,?_⟩
    rw [decoder_value hz,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
    exact sum_nonneg fun _ _ => by positivity
  have hu : ∀ a ∈ S, a ≤ hcount Q ⌊U⌋₊ ⌊V⌋₊/harmonicMass (band U V) := by
    rintro a ⟨T,ht,rfl⟩
    apply (div_le_div_of_nonneg_right (supported_bound hz ht) hp.le).trans_eq
    have hh : 0<harmonicMass (layer D k) :=
      pos_of_mul_pos_left hp (harmonic_nonneg (band U V))
    rw [normalizer,mul_div_mul_left _ _ hh.ne']
    rfl
  exact ⟨le_csSup ⟨_,hu⟩ he,csSup_le ⟨_,he⟩ hu⟩

end
end ShiftedCofactor
end
