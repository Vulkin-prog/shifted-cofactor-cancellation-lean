module

public import ShiftedCofactor.BasisData

/-! # Prime occurrences, powers and weighted split counts -/
open Finset
open scoped Classical
noncomputable section
namespace ShiftedCofactor
public section

open ArithmeticFunction
variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

theorem order_mul (hx : 0 < x) (hy : 0 < y) : order (x*y)=order x+order y :=
  cardFactors_mul hx.ne' hy.ne'

theorem order_prime (hp : p.Prime) : order p=1 := cardFactors_apply_prime hp

/-- The exact size of the labelled set counts multiplicities. -/
theorem labels_card (n : ℕ) : (labels n).card=order n := by
  simp [labels,card_sigma,order,cardFactors_eq_sum_factorization,Finsupp.sum]

theorem recover (hn : 0<n) : (∏ i ∈ labels n, i.1) = n := by
  rw [labels,prod_sigma]
  simpa using (Nat.prod_primeFactors_pow_factorization hn.ne').symm

theorem injective_labels (hx : 0 < x) (hy : 0 < y) (h : labels x=labels y) : x=y :=
  (recover hx).symm.trans ((congrArg (fun S : Finset Occurrence => ∏ i ∈ S, i.1) h).trans (recover hy))

theorem label_mono (hd : x ∣ n) (hn : 0 < n) : labels x ⊆ labels n := by
  have hx : x ≠ 0 := (Nat.pos_of_dvd_of_pos hd hn).ne'
  rintro ⟨p,i⟩ hi
  obtain ⟨hp,hi⟩ := mem_sigma.mp hi
  exact mem_sigma.mpr ⟨Nat.primeFactors_mono hd hn.ne' hp,mem_range.mpr
    ((mem_range.mp hi).trans_le ((Nat.factorization_le_iff_dvd hx hn.ne').mpr hd p))⟩

theorem level_mono (hd : x ∣ n) (hn : 0 < n) (z : ℕ) :
    level x z ≤ level n z := card_le_card (filter_subset_filter _ (label_mono hd hn))

theorem available (hd : x ∣ n) (hn : 0 < n) (hs : smooth x z) :
    labels x ⊆ small n z := fun i hi =>
  mem_filter.mpr ⟨label_mono hd hn hi,hs i.1 (mem_sigma.mp hi).1⟩

theorem order_le (hd : x ∣ n) (hn : 0 < n) (hs : smooth x z) :
    order x ≤ level n z := (labels_card x) ▸ card_le_card (available hd hn hs)

/-- Integral generating function for distinct subsets of a labelled supply. -/
theorem generating (S : Finset Occurrence) (t : ℝ) :
    ∑ T ∈ S.powerset, t ^ T.card = (1+t)^S.card := by
  simpa using (prod_one_add (s:=S) (f:=fun _ => t)).symm

/-- Exact pair generating function before imposing any profile constraint. -/
theorem all_selections (S T : Finset Occurrence) (r t : ℝ) :
    ∑ v ∈ S.powerset ×ˢ T.powerset, r^v.1.card*t^v.2.card =
    (1+r)^S.card*(1+t)^T.card := by
  rw [sum_product,← generating,← generating]
  simp_rw [← mul_sum,← sum_mul]

/-- A pointwise lower bound on the weight of each labelled split gives a
count bound even for nonsquarefree integers. -/
theorem count_selections (F : Finset (ℕ × ℕ)) (hd : 0 < d) (hm : 0 < m)
    (hx : ∀ v ∈ F, v.1 ∣ d ∧ smooth v.1 z)
    (hy : ∀ v ∈ F, v.2 ∣ m ∧ smooth v.2 z)
    (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hw : ∀ v ∈ F, X ≤ r^order v.1*t^order v.2) :
    F.card*X ≤ (1+r)^level d z*(1+t)^level m z := by
  let f (v : ℕ × ℕ) := (labels v.1,labels v.2)
  have hsub : F.image f ⊆ (small d z).powerset ×ˢ (small m z).powerset := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact mem_product.mpr ⟨mem_powerset.mpr (available (hx _ hw).1 hd (hx _ hw).2),
      mem_powerset.mpr (available (hy _ hw).1 hm (hy _ hw).2)⟩
  have hi : Set.InjOn f ↑F := by
    intro a ha b hb h
    exact Prod.ext (injective_labels (Nat.pos_of_dvd_of_pos (hx _ ha).1 hd)
      (Nat.pos_of_dvd_of_pos (hx _ hb).1 hd) (congrArg Prod.fst h))
      (injective_labels (Nat.pos_of_dvd_of_pos (hy _ ha).1 hm)
      (Nat.pos_of_dvd_of_pos (hy _ hb).1 hm) (congrArg Prod.snd h))
  rw [level,level,← all_selections]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  rw [sum_image hi]
  simpa only [sum_const,nsmul_eq_mul,f,labels_card] using sum_le_sum hw

end
end ShiftedCofactor
end
