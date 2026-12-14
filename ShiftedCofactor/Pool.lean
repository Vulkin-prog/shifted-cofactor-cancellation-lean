module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Profiles

/-! # Two unrestricted harmonic sums for the reduced factors -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

variable {D A : ℝ} {q w : Quad} {o i l : Fin 4} {τ υ : Triple}

open Real
variable {η c : ℝ} {S : Finset Quad}

theorem bank (hq : exchange D A r η h k q) (ht : τ ∈ choices o q) :
    leftProd (peel o q τ) ∈ leftBank D k ∧ rightProd (peel o q τ) ∈ rightBank A h := by
  have hl := hq.1.1
  have hp := remains ht hl
  have h₁ : 0<leftProd q := mul_pos (hl 0) (hl 1)
  have h₂ : 0<rightProd q := mul_pos (hl 2) (hl 3)
  have hk := left_layer ht hl
  rw [hq.2.2.1] at hk
  exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨mul_pos (hp 0) (hp 1),
    (Nat.le_of_dvd h₁ (left_dvd ht)).trans (Nat.le_floor hq.1.2.1.2)⟩,hk⟩,
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨mul_pos (hp 2) (hp 3),
    (Nat.le_of_dvd h₂ (right_dvd ht)).trans (Nat.le_floor hq.1.2.2.1.2)⟩,
      rough_dvd (right_dvd ht) hq.2.1.1⟩⟩

theorem four_caps (hq : exchange D A r η h k q) (i : Fin 4) : capped (q i) h := by
  have hl := hq.1.1
  have h₁ : 0<leftProd q := mul_pos (hl 0) (hl 1)
  have h₂ : 0<rightProd q := mul_pos (hl 2) (hl 3)
  fin_cases i
  · exact capped_dvd (Nat.dvd_mul_right _ _) h₁ hq.2.1.2.1
  · exact capped_dvd (Nat.dvd_mul_left _ _) h₁ hq.2.1.2.1
  · exact capped_dvd (Nat.dvd_mul_right _ _) h₂ hq.2.1.2.2.1
  exact capped_dvd (Nat.dvd_mul_left _ _) h₂ hq.2.1.2.2.1

theorem base_nonneg (hd : 1<D) (ha : 1<A) : 0 ≤ baseMass D A h k :=
  div_nonneg (mul_nonneg (harmonic_nonneg _) (harmonic_nonneg _))
    (mul_nonneg (log_pos hd).le (log_pos ha).le)

/-- The same bound for all four choices of the omitted position, on
all pairs of scales, including the diagonal. -/
theorem class_estimate (hc : margin r η c) (hh : 4 ≤ h) (hh' : 4 ≤ η*h)
    (hd : 1<D) (ha : 1<A) (hs : s ≤ j)
    (he : ∀ q ∈ S, exchange D A r η h k q)
    (hj : ∀ q ∈ S, scale (q 1)=j)
    (hw : ∀ q ∈ S, account q=s)
    (ho : ∀ q ∈ S, root q=o) :
    (∑ q ∈ S, mass q) ≤ 20*h^3*charge^3*r⁻¹*baseMass D A h k*exp (-c*j) := by
  have hx := div_pos (mul_pos (log_pos hd) (log_pos ha)) (show (0:ℝ)<20 by norm_num)
  have hm (q) (hq : q ∈ S) := scale_profile hc hh hh' hd ha (he q hq)
  have hp (q) (hq : q ∈ S) : profile r η j s (ceilingAt s) q := by
    rw [← hj _ hq,← hw _ hq]
    exact hm _ hq
  have hv (q) (hq : q ∈ S) : log D*log A/20*exp s ≤ logSizes o q := by
    rw [← hw _ hq,← ho _ hq]
    obtain ⟨hu,hv⟩ := main_scale (he _ hq)
    exact volume (he _ hq).1 hd ha hu (by omega) (account_ge hc hh hh' hd ha (he _ hq)).2
  have hb (w) (hw : w ∈ reduced o S) :
      leftProd w ∈ leftBank D k ∧ rightProd w ∈ rightBank A h := by
    obtain ⟨⟨q,τ⟩,hz,rfl⟩ := mem_image.mp hw
    obtain ⟨hq,hτ⟩ := mem_sigma.mp hz
    exact bank (he _ hq) hτ
  apply (fixed_root hc hs (fun q hq => (he _ hq).1)
    (fun q hq => four_caps (he _ hq)) hp hx hv hb).trans_eq
  unfold baseMass
  ring

end
end ShiftedCofactor
end
