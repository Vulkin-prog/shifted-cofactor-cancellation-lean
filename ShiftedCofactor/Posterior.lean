module

public import ShiftedCofactor.SharpMessage

/-! # A variational bound for arbitrary posterior lists -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

open Real Filter
open scoped ComplexConjugate Topology
variable {N E J F : Finset ℕ} {Y u : ℕ → ℕ → ℂ} {R : ℝ} {L : ℕ}

variable {p : ℕ → ℝ} {s m : ℕ} {α δ : ℝ}


/-- Probability vector on a finite fibre. -/
def posterior (F : Finset ℕ) (p : ℕ → ℝ) :=
  (∀ i ∈ F,0≤p i) ∧ ∑ i ∈ F,p i=1

/-- Divergence from the uniform conditional distribution. -/
def information (F : Finset ℕ) (p : ℕ → ℝ) :=
  ∑ i ∈ F,p i*log (p i*F.card)

/-- Success under a uniformly randomized cofactor. -/
def listRate (F : Finset ℕ) (s : ℕ) :=
  (min s F.card:ℕ)/(F.card:ℝ)

theorem gibbs_cell {x β r : ℝ} (hx : 0≤x) (hb : 0<β) (hr : 0<r) :
    x*log β+x-β/r ≤ x*log (x*r) := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul,add_zero]
    exact sub_nonpos.mpr (by positivity)
  have ht := log_le_sub_one_of_pos (show 0<β/(x*r) by positivity)
  rw [log_div hb.ne' (by positivity)] at ht
  have hv := mul_le_mul_of_nonneg_left ht h.le
  rw [mul_sub x,mul_sub x,show x*(β/(x*r))=β/r by field_simp] at hv
  linarith

theorem posterior_nonempty (hp : posterior F p) : F.Nonempty := by
  by_contra! h
  have := hp.2
  simp [h] at this

theorem variational_list (hp : posterior F p) (hs : J ⊆ F) (hl : J.card≤s)
    (ha : 1≤α) (hd : 0<δ) :
    (∑ i ∈ J,p i)*log α-log (1+(α-1)*δ) ≤
      information F p+((1+(α-1)*listRate F s)/(1+(α-1)*δ)-1) := by
  let B := 1+(α-1)*δ
  have hb : 0<B := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (sub_nonneg.mpr ha) hd.le)
  have hm : 0<(F.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (posterior_nonempty hp))
  have h₁ := zero_lt_one.trans_le ha
  let f (i : ℕ) := if i ∈ J then α else 1
  have he (i : ℕ) : 0<f i := by unfold f;split <;> positivity
  have hv := sum_le_sum (s:=F) (fun i hi => gibbs_cell (hp.1 i hi)
    (div_pos (he i) hb) hm)
  have hq : {i ∈ F | i ∈ J}=J := by ext i;simp [and_iff_right_of_imp (show i ∈ J → i ∈ F from fun h => hs h)]
  have hy (i : ℕ) :
      p i*log (f i/B)=(if i ∈ J then p i else 0)*log α-p i*log B := by
    rw [log_div (he i).ne' hb.ne']
    unfold f
    split <;> simp [mul_sub]
  simp_rw [hy] at hv
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,← sum_filter,
    hq,hp.2,one_mul,← sum_div,← sum_div] at hv
  have hq' (i : ℕ) : f i=1+(if i ∈ J then 1 else 0)*(α-1) := by
    unfold f;split <;> ring
  have hg : ∑ i ∈ F,f i=(F.card:ℝ)+J.card*(α-1) := by
    simp_rw [hq']
    rw [sum_add_distrib,← sum_mul,sum_boole,hq,sum_const,nsmul_eq_mul,mul_one]
  rw [hg] at hv
  have ht : ((F.card:ℝ)+J.card*(α-1))/B/F.card ≤ (1+(α-1)*listRate F s)/B := by
    have hh : (J.card:ℝ)≤(min s F.card:ℕ) :=
      Nat.cast_le.mpr (le_min hl (card_le_card hs))
    unfold listRate
    field_simp
    linarith [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr ha)]
  change _-log B ≤ _+((1+(α-1)*listRate F s)/B-1)
  unfold information
  linarith

/-- Exact information lower bound on each posterior supported on a list. -/
theorem certain_list (hp : posterior F p) (hs : J ⊆ F) (hl : J.card≤s)
    (hh : ∑ i ∈ J,p i=1) :
    log ((F.card:ℝ)/(min s F.card:ℕ)) ≤ information F p := by
  have hm : 0<(F.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (posterior_nonempty hp))
  have hj : 0<J.card := card_pos.mpr (by by_contra! he;simp [he] at hh)
  have hu := le_min hl (card_le_card hs)
  have hg : 0<((min s F.card:ℕ):ℝ) := Nat.cast_pos.mpr (hj.trans_le hu)
  have hv := sum_le_sum (s:=J) (fun i hi =>
    gibbs_cell (hp.1 i (hs hi)) (div_pos hm hg) hm)
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,hh,sum_const,nsmul_eq_mul,
    div_right_comm,div_self hm.ne',one_mul] at hv
  have hz : (J.card:ℝ)*(1/(min s F.card:ℕ))≤1 := by
    rw [← mul_div_assoc,mul_one,div_le_one hg]
    exact Nat.cast_le.mpr hu
  have ho : ∑ i ∈ F \ J,p i=0 := by linarith [sum_sdiff (f:=p) hs,hp.2]
  have hh' := (sum_eq_zero_iff_of_nonneg (fun _ h =>
    hp.1 _ (mem_sdiff.mp h).1)).mp ho
  unfold information
  rw [← sum_sdiff hs,sum_eq_zero (fun i hi => by rw [hh' i hi,zero_mul])]
  linarith

end
end ShiftedCofactor
end
