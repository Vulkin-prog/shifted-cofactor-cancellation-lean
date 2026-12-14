module

public import ShiftedCofactor.BasisData
public import ShiftedCofactor.Periodic
public import ShiftedCofactor.Rough

/-! # Exact local factors for shifted squarefreeness -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
@[expose] public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

/-- The squarefree test at p with a possible restriction on the unshifted
integer. -/
def localPass (P : Finset ℕ) (b p n : ℕ) :=
  (p ∈ P → ¬p ∣ n) ∧ ¬p^2 ∣ n+b

/-- Density of the original restriction at p. -/
def prior (P : Finset ℕ) (p : ℕ) := if p ∈ P then 1-1/(p:ℝ) else 1

theorem hits_split (N : ℕ) (P Q : ℕ → Prop) :
    hits N (fun n => P n ∧ Q n) + hits N (fun n => P n ∧ ¬Q n) = hits N P := by
  simpa [hits,filter_filter] using
    card_filter_add_card_filter_not (s:= {n ∈ range N | P n}) Q

theorem hits_single (hm : 0<m) (b : ℕ) : hits m (fun n => m ∣ n+b)=1 := by
  let r := (m-b%m)%m
  have hr : r<m := Nat.mod_lt _ hm
  have he : r+b ≡ 0 [MOD m] := by
    have hi : r ≡ m-b%m [MOD m] := by simp [r,Nat.ModEq]
    have hj : b ≡ b%m [MOD m] := by simp [Nat.ModEq]
    apply (hi.add hj).trans
    rw [Nat.sub_add_cancel (Nat.mod_lt _ hm).le]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  let : DecidablePred (fun n => m ∣ n+b) := fun _ => Classical.propDecidable _
  unfold hits
  apply card_eq_one.mpr
  refine ⟨r,?_⟩
  ext n
  rw [mem_filter,mem_range,mem_singleton]
  constructor
  · rintro ⟨hn,hb⟩
    exact (Nat.ModEq.add_right_cancel' b ((Nat.modEq_zero_iff_dvd.mpr hb).trans he.symm)
      ).eq_of_lt_of_lt hn hr
  rintro rfl
  exact ⟨hr,Nat.modEq_zero_iff_dvd.mp he⟩

theorem prior_count (hp : p.Prime) :
    hits (p^2) (fun n => p ∈ P → ¬p ∣ n) = if p ∈ P then p*(p-1) else p^2 := by
  by_cases he : p ∈ P
  · rw [ite_eq_left he,hits_iff (Q:=fun n => ¬p∣n) (by simp [he])]
    have hh := hits_split p (fun _ => True) (fun n => p∣n)
    have hu : hits p (fun n => p∣n)=1 := by simpa using hits_single hp.pos 0
    simp only [true_and,hu,show hits p (fun _ => True)=p by simp [hits]] at hh
    have ht : periodic p (fun n => ¬p∣n) :=
      fun _ _ h => not_congr (h.dvd_iff (dvd_refl _))
    have hv := hits_repeat ht p 0
    rw [sq,← Nat.add_zero (p*p),hv,show hits 0 _=0 by simp [hits],add_zero]
    congr 1
    omega
  simp [he,hits]

theorem rejected (hp : p.Prime) :
    hits (p^2) (fun n => (p ∈ P → ¬p ∣ n) ∧ p^2 ∣ n+b) =
      if p ∈ P ∧ p ∣ b then 0 else 1 := by
  have h (n : ℕ) (hn : p^2 ∣ n+b) : p ∣ n ↔ p ∣ b := by
    have hi : p∣n+b := (show p∣p^2 by rw [sq];exact Nat.dvd_mul_right _ _).trans hn
    exact ⟨fun hd => (Nat.dvd_add_right hd).mp hi,fun hd => (Nat.dvd_add_left hd).mp hi⟩
  split
  · next he =>
    rw [hits_iff (Q:=fun _ => False) (by
      intro n
      exact iff_false_intro (fun hn => hn.1 he.1 ((h n hn.2).mpr he.2)))]
    simp [hits]
  next he =>
    rw [hits_iff (Q:=fun n => p^2∣n+b) (fun n =>
      ⟨And.right,fun hn => ⟨fun ht hd => he ⟨ht,(h n hn).mp hd⟩,hn⟩⟩)]
    exact hits_single (pow_pos hp.pos _) _

theorem local_fraction (hp : p.Prime) :
    (hits (p^2) (localPass P b p):ℝ)/(p:ℝ)^2=prior P p*survival P b p := by
  have hh := hits_split (p^2) (fun n => p ∈ P → ¬p ∣ n) (fun n => p^2 ∣ n+b)
  rw [rejected hp,prior_count hp] at hh
  have ha : (1:ℝ)<p := Nat.one_lt_cast.mpr hp.one_lt
  have hb : (p:ℝ)-1≠0 := by linarith
  have hc := hp.one_le
  unfold prior survival localPass
  by_cases h₁ : p ∈ P <;> by_cases h₂ : p∣b <;>
    simp only [h₁,h₂,and_true,and_false,ite_true,ite_false] at hh ⊢ <;>
    have ht := congrArg (Nat.cast (R:=ℝ)) hh <;>
    push_cast [Nat.cast_sub hc] at ht <;> field_simp <;> linarith

end
end ShiftedCofactor
end
