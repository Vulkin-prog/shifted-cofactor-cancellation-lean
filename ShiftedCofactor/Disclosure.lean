module

public import ShiftedCofactor.Message

/-! # Product tests with countable side information -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

open Real Filter
open scoped ComplexConjugate Topology
variable {N E J F : Finset ℕ} {Y u : ℕ → ℕ → ℂ} {R : ℝ} {L : ℕ}

variable {K w p : ℕ → ℕ → ℝ} {a : ℕ → ℂ} {T : ℕ → ℕ → ℂ} {F₀ : ℕ → Finset ℕ}
variable {H t : ℝ}


/-- Joint probability of product n and message j. -/
def joint (E : Finset ℕ) (w K : ℕ → ℕ → ℝ) (n j : ℕ) :=
  ∑ d ∈ E,w n d*K d j

/-- Domination by the mass of each representation. The values can
incorporate any shift, multiplicative multiplier or bounded label. -/
def dominated (N E : Finset ℕ) (Y : ℕ → ℕ → ℂ) (w : ℕ → ℕ → ℝ) :=
  ∀ n ∈ N, ∀ d ∈ E, ‖Y n d‖≤w n d

/-- Optimal value of a message-dependent product test for the fixed
divisor coefficients, expressed by complex duality. -/
def messageValue (N E : Finset ℕ) (Y : ℕ → ℕ → ℂ) (K : ℕ → ℕ → ℝ) (a : ℕ → ℂ) :=
  ∑ n ∈ N, ∑' j, ‖report E Y K a n j‖

theorem joint_sum (hk : channel E K) (w : ℕ → ℕ → ℝ) (n : ℕ) :
    HasSum (joint E w K n) (∑ d ∈ E,w n d) := by
  apply hasSum_sum (f:=fun d j => w n d*K d j)
  intro d hd
  simpa only [mul_one] using (hk d hd).2.mul_left (w n d)

theorem dominated_report (hw : dominated N E Y w) (hk : channel E K)
    (ha : boundedTest a) {n : ℕ} (hn : n ∈ N) (j : ℕ) :
    ‖report E Y K a n j‖≤joint E w K n j := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro d hd
  have hp := (hk d hd).1 j
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _) (ha d)).trans
    (hw n hn d hd)) hp

theorem summable_report (hw : dominated N E Y w) (hk : channel E K)
    (ha : boundedTest a) {n : ℕ} (hn : n ∈ N) :
    Summable (fun j => ‖report E Y K a n j‖) :=
  (joint_sum hk w n).summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (dominated_report hw hk ha hn)

/-- Countable alphabets and arbitrary complex tests of the observed pair. -/
theorem disclosure (hw : dominated N E Y w) (hk : channel E K)
    (ha : boundedTest a) (ht : ∀ n ∈ N,boundedTest (T n)) :
    ‖∑ n ∈ N, ∑' j, report E Y K a n j*T n j‖ ≤ messageValue N E Y K a := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n hn
  have he (j : ℕ) : ‖report E Y K a n j*T n j‖ ≤ ‖report E Y K a n j‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (ht n hn j)
  have hs := summable_report hw hk ha hn
  have hg := hs.of_nonneg_of_le (fun j => norm_nonneg _) he
  exact (norm_tsum_le_tsum_norm hg).trans (hg.tsum_le_tsum he hs)

/-- Proposition 4.3. The retained sets may vary with the row and need
not consist of the most likely symbols. -/
theorem top_messages (hc : cutBound N E Y R) (hw : dominated N E Y w)
    (hk : channel E K) (ha : boundedTest a) (hf : ∀ n ∈ N,(F₀ n).card≤L) :
    messageValue N E Y K a ≤ √(2*L)*R+
      ∑ n ∈ N, ((∑ d ∈ E,w n d)-∑ j ∈ F₀ n,joint E w K n j) := by
  apply le_trans _ (add_le_add_left (kept hf (report_energy hc hk ha F₀)) _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  let u (j : ℕ) : ℂ := ‖report E Y K a n j‖
  have hp := summable_report hw hk ha hn
  have hu (j : ℕ) : ‖u j‖=‖report E Y K a n j‖ := by
    simp [u]
  have h := tail_comparison (x:=u) (joint_sum hk w n)
    (fun j => (hu j).trans_le (dominated_report hw hk ha hn j)) (F₀ n)
  simp_rw [hu] at h
  unfold u at h
  rw [← Complex.ofReal_tsum,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)] at h
  exact h

end
end ShiftedCofactor
end
