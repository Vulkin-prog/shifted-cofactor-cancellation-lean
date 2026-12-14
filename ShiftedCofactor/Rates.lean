module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Labels

/-! # The same subcritical exponent at two different scales -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {η c : ℝ}

/-- Both generating functions have the same limiting exponential rate. -/
theorem common_rate (hr : 0 < r) :
    directRate r 0 = J r ∧ reverseRate r 0 = J r := by
  have he : log (1+r⁻¹)=log (1+r)-log r := by
    rw [← log_div (by positivity) hr.ne']
    congr 1
    field_simp
    ring
  unfold directRate reverseRate J excess
  rw [he,log_inv]
  constructor <;> ring

/-- A fixed margin works for every pair of shells once the ratio is subcritical. -/
theorem choose_margin (hr : 0<r) (hr' : r<1) (hj : J r<1) :
    ∃ η c, margin r η c := by
  have h₁ : Continuous (directRate r) := by unfold directRate;fun_prop
  have h₂ : Continuous (reverseRate r) := by unfold reverseRate excess;fun_prop
  have h₃ : Continuous (excess r) := by unfold excess;fun_prop
  have he : 0 < excess r 0 := by unfold excess;linarith
  have h : ∀ᶠ e in 𝓝[>] (0:ℝ),
      0<e ∧ directRate r e<1 ∧ reverseRate r e<1 ∧ 0<excess r e := by
    have ha := (h₁.continuousAt (x:=0)).eventually
      (gt_mem_nhds ((common_rate hr).1.trans_lt hj))
    have hb := (h₂.continuousAt (x:=0)).eventually
      (gt_mem_nhds ((common_rate hr).2.trans_lt hj))
    have hg := (h₃.continuousAt (x:=0)).eventually (lt_mem_nhds he)
    filter_upwards [self_mem_nhdsWithin,ha.filter_mono nhdsWithin_le_nhds,
      hb.filter_mono nhdsWithin_le_nhds,hg.filter_mono nhdsWithin_le_nhds] with e he ha hb hg
    exact ⟨he,ha,hb,hg⟩

  obtain ⟨e,h₀,ha,hb,hg⟩ := h.exists
  let c := min (1-directRate r e) (min (1-reverseRate r e) (excess r e*log r⁻¹))
  have hp := log_pos ((one_lt_inv₀ hr).mpr hr')
  have hc : 0 < c := lt_min (sub_pos.mpr ha)
    (lt_min (sub_pos.mpr hb) (mul_pos hg hp))
  refine ⟨e,c,hr,hr',h₀,hc,hg,?_,?_,?_⟩
  · exact le_sub_comm.mp (min_le_left _ _)
  · exact le_sub_comm.mp ((min_le_right _ _).trans (min_le_left _ _))
  exact (min_le_right _ _).trans (min_le_right _ _)

theorem log_pair_bound (F : Finset (ℕ × ℕ)) (hd : 0 < d) (hm : 0 < m)
    (hx : ∀ v ∈ F, v.1 ∣ d ∧ smooth v.1 z)
    (hy : ∀ v ∈ F, v.2 ∣ m ∧ smooth v.2 z)
    (hr : 0 < r) (ht : 0 < t)
    (hw : ∀ v ∈ F, X ≤ order v.1*log r+order v.2*log t) :
    F.card ≤ exp (level d z*log (1+r)+level m z*log (1+t)-X) := by
  rw [Real.exp_sub,le_div_iff₀ (exp_pos _),exp_add,exp_natCast_mul,exp_natCast_mul,
    exp_log (by positivity),exp_log (by positivity)]
  apply count_selections F hd hm hx hy hr.le ht.le
  intro a ha
  have h := Real.exp_le_exp.mpr (hw a ha)
  rwa [exp_add,exp_natCast_mul,exp_natCast_mul,exp_log hr,exp_log ht] at h

/-- Count the remaining exchanged factors after deleting at most one prime
from either side. All sizes include multiplicity. -/
theorem direct_count (F : Finset (ℕ × ℕ)) (hd : 0 < d) (hm : 0 < m)
    (hx : ∀ v ∈ F, v.1 ∣ d ∧ smooth v.1 z)
    (hy : ∀ v ∈ F, v.2 ∣ m ∧ smooth v.2 z)
    (hc : margin r η c) (hd' : level d z ≤ (r+η)*j) (hm' : level m z ≤ (1+η)*j)
    (ho : ∀ v ∈ F, order v.2 ≤ order v.1+1) :
    F.card ≤ exp (log r⁻¹+j-c*j) := by
  obtain ⟨hr,hr',_,_,_,h,_,_⟩ := hc
  have hp := log_pos ((one_lt_inv₀ hr).mpr hr')
  refine (log_pair_bound F hd hm hx hy (inv_pos.mpr hr) hr (X := -log r⁻¹) ?_).trans
    (Real.exp_le_exp.mpr ?_)
  · intro v hv
    rw [log_inv] at hp ⊢
    have he : (order v.2:ℝ) ≤ order v.1+1 := by exact_mod_cast ho v hv
    nlinarith
  have ha := mul_le_mul_of_nonneg_right hd' (log_nonneg (show 1≤1+r⁻¹ by simp [hr.le]))
  have hb := mul_le_mul_of_nonneg_right hm' (log_nonneg (show 1≤1+r by linarith))
  unfold directRate at h
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) j)]

/-- Count the unexchanged factors at the smaller scale. The excess order
pays for the entire separation j-s between the two scales. -/
theorem reverse_count (F : Finset (ℕ × ℕ)) (hd : 0 < d) (hm : 0 < m)
    (hx : ∀ v ∈ F, v.1 ∣ d ∧ smooth v.1 z)
    (hy : ∀ v ∈ F, v.2 ∣ m ∧ smooth v.2 z)
    (hc : margin r η c) (hs : s ≤ j)
    (hd' : level d z ≤ (r+η)*s) (hm' : level m z ≤ (1+η)*s)
    (ho : ∀ v ∈ F, order v.1+excess r η*j ≤ (order v.2:ℝ)+1) :
    F.card ≤ exp (log r⁻¹+s-c*j) := by
  obtain ⟨hr,hr',_,_,_,_,h,hg⟩ := hc
  have hp := log_pos ((one_lt_inv₀ hr).mpr hr')
  refine (log_pair_bound F hd hm hx hy hr (inv_pos.mpr hr)
    (X := (excess r η*j-1)*log r⁻¹) ?_).trans (Real.exp_le_exp.mpr ?_)
  · intro v hv
    have he := mul_le_mul_of_nonneg_right (ho v hv) hp.le
    rw [log_inv] at he ⊢
    linarith
  have ha := mul_le_mul_of_nonneg_right hd' (log_nonneg (show 1≤1+r by linarith))
  have hb := mul_le_mul_of_nonneg_right hm' (log_nonneg (show 1≤1+r⁻¹ by simp [hr.le]))
  unfold reverseRate at h
  have hst : (s:ℝ)≤j := by exact_mod_cast hs
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) s),
    mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hst)]

end
end ShiftedCofactor
end
