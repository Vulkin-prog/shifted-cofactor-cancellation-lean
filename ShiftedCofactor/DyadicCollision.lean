module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Normalization

/-! # All collisions in one dyad pair, without regularity assumptions -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

variable {T V : Finset (ℕ × ℕ)}

theorem sieved_mem (ha : 1<A) : m ∈ sieved A h ↔ inside A m ∧ rough m h := by
  rw [sieved,mem_filter,mem_Ioc,Nat.floor_lt (by linarith),Nat.le_floor_iff (by linarith)]
  rfl

theorem sieved_upper (ha : ready A h) :
    harmonicMass (sieved A h) ≤ 12*charge*exp 30*rho h := by
  have hh := log_pos ha.1
  have hp := rho_pos h
  have ht := zero_lt_one.trans ha.1
  have he (m) (hm : m ∈ sieved A h) := (sieved_mem ha.1).mp hm
  have hb := right_envelope reciprocal_mild ht he (right_upper ha)
  have hv := mean_bound ht (fun _ h => (he _ h).1) reciprocal_mild (by positivity) hb
  apply le_of_mul_le_mul_left _ hh
  exact hv.trans_eq (by ring)

theorem pair_union {U : Finset (ℕ × ℕ)} (hu : T ⊆ V ∪ U) :
    weightPairs T ≤ weightPairs V+weightPairs U := by
  unfold weightPairs
  apply (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity)).trans
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

theorem pair_product (F G : Finset ℕ) :
    weightPairs (F ×ˢ G)=harmonicMass F*harmonicMass G := by
  rw [weightPairs,harmonicMass,harmonicMass,sum_product,sum_mul]
  simp_rw [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem base_bound (hd : fit D r η k) (ha : ready A h) :
    baseMass D A h (k+1) ≤
      32*exp 46*exp 30*harmonicMass (layer D (k+1))*rho h := by
  rw [baseMass,div_le_iff₀ (mul_pos (log_pos hd.1) (log_pos ha.1))]
  have ht := layer_pos hd
  have hl := log_pos hd.1
  apply (mul_le_mul hd.2.2.2.2.2.2 (right_mass ha) (harmonic_nonneg _) (by positivity)).trans_eq
  ring

/-- All rival pairs in the experiment restricted to the rough dyad.
The final term, unlike the first, tends to zero with A for fixed h. -/
theorem dyadic_collisions (hc : margin r η c) (hd : fit D r η k) (ha : ready A h)
    (hh : 4≤h) (ht : 4≤η*h) (hx : 2*x+2 ≤ h)
    (hs : ∀ b ∈ T, b.1 ∈ layer D (k+1) ∧ b.2 ∈ sieved A h ∧ rival D (k+1) b.1 b.2) :
    weightPairs T ≤ harmonicMass (layer D (k+1))*
      (totalLoss r η c h x*rho h+front*exp (-(perturb η)^2*log (log A))) := by
  let L := layer D (k+1)
  let M := sieved A h
  let E := {n ∈ L | ¬usual r η h n}
  let G := {n ∈ M | ¬usual 1 η h n}
  let H := {n ∈ M | (order n:ℝ) ≤ (1-η)*log (log A)}
  let Z := {b ∈ T | regular D A r η h b.1 b.2}
  have hM (n) (hn : n ∈ M) := (sieved_mem ha.1).mp hn
  have hE := d_exceptions (F:=E) hc hd hx (fun _ h => (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2)
  have hG := m_exceptions (F:=G) hc ha hx (fun _ h => hM _ (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2)
  have hH := lower_order (F:=H) (parameters hc).1 (parameters hc).2.1 ha
    (fun _ h => hM _ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have hZ := collisions (T:=Z) (k:=k+1) hc hh ht hd.1 ha.1 (by
    intro b hb
    obtain ⟨hb',hr⟩ := mem_filter.mp hb
    obtain ⟨hy,hm,hw⟩ := hs _ hb'
    exact ⟨hy,(hM _ hm).1,hr,hw⟩)
  have hu : T ⊆ ((E ×ˢ M) ∪ (L ×ˢ (G ∪ H))) ∪ Z := by
    intro b hb
    obtain ⟨hy,hm,_⟩ := hs _ hb
    by_cases he : usual r η h b.1
    · by_cases hg : usual 1 η h b.2
      · by_cases hv : (order b.2:ℝ) ≤ (1-η)*log (log A)
        · exact mem_union_left _ (mem_union_right _ (mem_product.mpr
            ⟨hy,mem_union_right _ (mem_filter.mpr ⟨hm,hv⟩)⟩))
        have hz := ((in_layer hd.1).mp hy).2.2
        have hl : order b.1 ≤ (r+η)*log (log D) := by
          rw [hz,Nat.cast_add,Nat.cast_one]
          exact hd.2.2.2.2.1
        exact mem_union_right _ (mem_filter.mpr ⟨hb,(hM _ hm).2,he.1,hg.1,
          fun j hj => ⟨he.2 j hj,hg.2 j hj⟩,hl,(not_le.mp hv).le⟩)
      exact mem_union_left _ (mem_union_right _ (mem_product.mpr
        ⟨hy,mem_union_left _ (mem_filter.mpr ⟨hm,hg⟩)⟩))
    exact mem_union_left _ (mem_union_left _ (mem_product.mpr
      ⟨mem_filter.mpr ⟨hy,he⟩,hm⟩))
  have hc' := hZ.trans (mul_le_mul_of_nonneg_left (base_bound hd ha)
    (cost_nonneg hc.1 hc.2.2.2.1 _))
  apply (pair_union hu).trans
  apply (add_le_add (pair_union (Subset.refl _)) hc').trans
  rw [pair_product,pair_product]
  have h₁ := mul_le_mul hE (sieved_upper ha) (harmonic_nonneg _) ((harmonic_nonneg _).trans hE)
  have h₂ := mul_le_mul_of_nonneg_left
    ((hm_union (F:=G) (G:=H) (Subset.refl _)).trans (add_le_add hG hH)) (harmonic_nonneg L)
  apply (add_le_add_left (add_le_add h₁ h₂) _).trans_eq
  unfold totalLoss L;ring

end
end ShiftedCofactor
end
