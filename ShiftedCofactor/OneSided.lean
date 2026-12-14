module

public import ShiftedCofactor.Divisibility

/-! # A one-sided estimate for the sparse limit -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

variable {U V : ℝ}

/-- The cost of comparable replacements of equal total order. -/
theorem replacements (hx : 2<x) (he : scale x=j)
    (hF : ∀ y ∈ F,x<2*y ∧ y<2*x ∧ order y=order x) :
    harmonicMass F ≤ 2*front*exp (-(j:ℝ)/2)*2^order x := by
  have hf (y) (h : y ∈ F) : (x:ℝ)/2<y ∧ (y:ℝ)≤2*x :=
    ⟨(div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by
      linarith [show (x:ℝ)<2*y by exact_mod_cast (hF y h).1]),
      by exact_mod_cast (hF y h).2.1.le⟩
  have ht := weighted_count (by exact_mod_cast hx : (3:ℝ)≤x) (by norm_num : (0:ℝ)≤1/2)
    (by norm_num) hf
  have hl := log_pos (show (1:ℝ)<x by exact_mod_cast (show 1<x by omega))
  have he' := (le_log_iff_exp_le hl).mpr (scale_lo hx)
  rw [he] at he'
  rw [rpow_def_of_pos hl] at ht
  have hp := front_pos
  have hh : harmonicMass F = (∑ n ∈ F, (1/2:ℝ)^order n/n)*2^order x := by
    rw [harmonicMass,sum_mul]
    apply sum_congr rfl
    intro n h
    rw [(hF _ h).2.2,div_mul_eq_mul_div,← mul_pow]
    norm_num
  rw [hh]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  linarith

theorem weighted_divisors (hd : 0<d) (hs : ∀ x ∈ F,2<x ∧ x∣d ∧ scale x=j) :
    ∑ x ∈ F, (2:ℝ)^order x ≤ 3^level d (ceilingAt j) := by
  have hi : Set.InjOn labels ↑F :=
    fun a ha b hb he => injective_labels
      (Nat.pos_of_dvd_of_pos (hs _ ha).2.1 hd) (Nat.pos_of_dvd_of_pos (hs _ hb).2.1 hd) he
  have he : F.image labels ⊆ (small d (ceilingAt j)).powerset := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨ht,hu,hv⟩ := hs x hx
    apply mem_powerset.mpr
    apply available hu hd
    rw [← hv]
    exact smooth_of_le (scale_upper (by omega) (by omega))
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun s => (2:ℝ)^s.card) he
    (fun _ _ _ => by positivity)
  rw [sum_image hi,generating] at hh
  norm_num [labels_card] at hh
  exact hh

theorem replacements_band (hx : 2<x) (he : scale x=j)
    (hu : 1≤U) (hv : U≤V) (hw : 1≤harmonicMass (band U V))
    (ht : ∀ m ∈ F,m ∈ band U V ∧ ∃ y, y∣m ∧ x<2*y ∧ y<2*x ∧ order y=order x) :
    harmonicMass F ≤ (2*front*exp (-(j:ℝ)/2)*2^order x)*(3*harmonicMass (band U V)) := by
  choose! g hg using (fun m h => (ht m h).2)
  have hh (y) (h : y ∈ F.image g) : x<2*y ∧ y<2*x ∧ order y=order x := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    exact (hg m hm).2
  apply le_trans _ (mul_le_mul_of_nonneg_right (replacements hx he hh)
    (mul_nonneg (by norm_num) (harmonic_nonneg _)))
  unfold harmonicMass
  rw [← sum_fiberwise_of_maps_to (fun n hn => mem_image_of_mem g (show n ∈ F from hn)),sum_mul]
  apply sum_le_sum
  intro y h
  have hp : 0<y := by have := (hh _ h).1;omega
  apply divides_band hp hu hv hw
  intro n hn
  obtain ⟨hm,he⟩ := mem_filter.mp hn
  exact ⟨(ht _ hm).1,he ▸ (hg _ hm).1⟩

theorem sparse_shell (hd : 0<d) (hl : (level d (ceilingAt j):ℝ) ≤ 3/8*j)
    (hu : 1≤U) (hv : U≤V) (hw : 1≤harmonicMass (band U V))
    (ht : ∀ m ∈ F,m ∈ band U V ∧ ∃ x, (2<x ∧ x∣d ∧ scale x=j) ∧
      ∃ y, y∣m ∧ x<2*y ∧ y<2*x ∧ order y=order x) :
    harmonicMass F ≤ 6*front*exp (-(j:ℝ)/20)*harmonicMass (band U V) := by
  choose! g hg hg' using (fun m h => (ht m h).2)
  have hh (x) (h : x ∈ F.image g) : 2<x ∧ x∣d ∧ scale x=j := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    exact hg m hm
  have h₁ : harmonicMass F ≤ ∑ x ∈ F.image g,
      (2*front*exp (-(j:ℝ)/2)*2^order x)*(3*harmonicMass (band U V)) := by
    unfold harmonicMass
    rw [← sum_fiberwise_of_maps_to (fun n hn => mem_image_of_mem g (show n ∈ F from hn))]
    apply sum_le_sum
    intro x h
    apply replacements_band (hh _ h).1 (hh _ h).2.2 hu hv hw
    intro n hn
    obtain ⟨hm,he⟩ := mem_filter.mp hn
    exact ⟨(ht _ hm).1,he ▸ hg' _ hm⟩
  rw [← sum_mul,← mul_sum] at h₁
  have hp := front_pos
  have hm := harmonic_nonneg (band U V)
  have hn := h₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (weighted_divisors hd hh) (by positivity)) (by positivity))
  apply hn.trans
  have hlog : log 3 ≤ 6/5 := by
    have hz := log_le_sub_one_of_pos (show (0:ℝ)<3/2 by norm_num)
    rw [log_div (by norm_num) (by norm_num)] at hz
    linarith [log_two_lt_d9]
  have he : exp (-(j:ℝ)/2)*3^level d (ceilingAt j) ≤ exp (-(j:ℝ)/20) := by
    rw [← exp_log (by norm_num : (0:ℝ)<3),← exp_natCast_mul,← exp_add,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hlog
      (Nat.cast_nonneg (α:=ℝ) (level d (ceilingAt j)))]
  have hb := mul_le_mul_of_nonneg_right he (mul_nonneg hp.le hm)
  linarith

end
end ShiftedCofactor
end
