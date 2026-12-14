module

public import ShiftedCofactor.PhaseChoice

/-! # The divisor channel and the list of likely messages -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

open Real Filter
open scoped ComplexConjugate Topology
variable {N E J F : Finset ℕ} {Y u : ℕ → ℕ → ℂ} {R : ℝ} {L : ℕ}


variable {K : ℕ → ℕ → ℝ} {a : ℕ → ℂ} {F₀ : ℕ → Finset ℕ}

/-- The kernel is a probability law on messages for each divisor. -/
def channel (E : Finset ℕ) (K : ℕ → ℕ → ℝ) :=
  ∀ d ∈ E, (∀ j,0≤K d j) ∧ HasSum (K d) 1

/-- Signed mass after disclosure. The same kernel is used on every product. -/
def report (E : Finset ℕ) (Y : ℕ → ℕ → ℂ) (K : ℕ → ℕ → ℝ)
    (a : ℕ → ℂ) (n j : ℕ) := ∑ d ∈ E,a d*Y n d*(K d j:ℂ)

theorem message_bound (hc : cutBound N E Y R) (hk : channel E K)
    (ha : boundedTest a) (J : Finset ℕ) :
    cutBound N J (report E Y K a) R := by
  intro z T hz ht
  let v (d : ℕ) := ∑ j ∈ J,z j*(K d j:ℂ)
  let a' (d : ℕ) := if d ∈ E then a d*v d else 0
  have hv : boundedTest a' := by
    intro d
    unfold a'
    split
    · next h =>
      obtain ⟨hn,hh⟩ := hk d h
      have hu : ‖v d‖≤1 := by
        apply (norm_sum_le _ _).trans
        apply le_trans _ ((hh.summable.sum_le_tsum J (fun j _ => hn j)).trans_eq hh.tsum_eq)
        apply sum_le_sum
        intro j _
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn j)]
        exact mul_le_of_le_one_left (hn j) (hz j)
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans (ha d)
    simp
  have hrow (n : ℕ) : ∑ j ∈ J,z j*report E Y K a n j=∑ d ∈ E,a' d*Y n d := by
    simp only [report,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro d hd
    simp only [a',hd,↓reduceIte,v,mul_sum,sum_mul]
    exact sum_congr rfl (fun _ _ => by ring)
  simp_rw [hrow]
  exact hc a' T hv ht

/-- Any row-dependent finite selection, with no bound on the total
number of different messages kept across all rows. -/
theorem report_energy (hc : cutBound N E Y R) (hk : channel E K)
    (ha : boundedTest a) (F : ℕ → Finset ℕ) :
    ∑ n ∈ N, √(∑ j ∈ F n, ‖report E Y K a n j‖^2) ≤ √2*R := by
  apply le_trans _ (row_energy (message_bound hc hk ha (N.biUnion F)))
  apply sum_le_sum
  intro n hn
  exact sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg
    (subset_biUnion_of_mem F hn) (fun _ _ _ => by positivity))

theorem kept (hf : ∀ n ∈ N,(F₀ n).card≤L)
    (hx : ∑ n ∈ N, √(∑ j ∈ F₀ n, ‖u n j‖^2) ≤ √2*R) :
    ∑ n ∈ N, ∑ j ∈ F₀ n, ‖u n j‖ ≤ √(2*L)*R := by
  rw [sqrt_mul (by norm_num),mul_comm (√2),mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hx (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  have hh := sum_mul_sq_le_sq_mul_sq (F₀ n) (fun _ => (1:ℝ)) (fun j => ‖u n j‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  rw [← sqrt_mul (by positivity)]
  exact le_sqrt_of_sq_le (hh.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hf n hn)) (sum_nonneg fun _ _ => by positivity)))

theorem tail_comparison {x : ℕ → ℂ} {p : ℕ → ℝ} {b : ℝ} (hp : HasSum p b)
    (hx : ∀ j,‖x j‖≤p j) (J : Finset ℕ) :
    ‖∑' j,x j‖ ≤ (∑ j ∈ J,‖x j‖)+(b-∑ j ∈ J,p j) := by
  have hs := hp.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hx
  apply (norm_tsum_le_tsum_norm hs).trans
  rw [← hs.sum_add_tsum_compl (s:=J),← hp.tsum_eq,
    ← hp.summable.sum_add_tsum_compl (s:=J),add_sub_cancel_left]
  have hv := (hs.subtype (fun j => j ∉ J)).tsum_le_tsum
    (g:=p ∘ Subtype.val) (fun j => hx j.val) (hp.summable.subtype (fun j => j ∉ J))
  exact add_le_add_right hv _

end
end ShiftedCofactor
end
