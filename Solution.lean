module

public import ShiftedCofactor

/-! # Proofs of the advertised statements -/

open Finset Filter Real MeasureTheory
open ArithmeticFunction (liouville moebius)
open scoped Classical Topology ComplexConjugate ENNReal
noncomputable section
namespace ShiftedCofactor
@[expose] public section
variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y D A U V η c : ℝ}

/-- Strict monotonicity including the endpoint at zero. -/
theorem Results.J_strict : StrictMonoOn J (Set.Ici 0) :=
  ShiftedCofactor.J_strict

/-- An exact characterization of the root, avoiding a decimal cutoff. -/
theorem Results.root_unique :
    ∃! s : ℝ, 0≤s ∧ J s=1 :=
  ShiftedCofactor.root_unique

/-- The half layer lies strictly below the threshold. -/
theorem Results.half_subcritical : J (1/2)<1 :=
  ShiftedCofactor.half_subcritical

/-- Every parameter of the old one-sided method fails at the half
layer, with a common positive gap. -/
theorem Results.half_one_sided (ht : 1<t) : 51/50 ≤ 1/2*log (1+t)+1/t :=
  ShiftedCofactor.half_one_sided ht

/-- Both generating functions have the same limiting exponential rate. -/
theorem Results.common_rate (hr : 0 < r) :
    directRate r 0 = J r ∧ reverseRate r 0 = J r :=
  ShiftedCofactor.common_rate hr

/-- A fixed margin works for every pair of shells once the ratio is subcritical. -/
theorem Results.choose_margin (hr : 0<r) (hr' : r<1) (hj : J r<1) :
    ∃ η c, margin r η c :=
  ShiftedCofactor.choose_margin hr hr' hj

/-- Integral generating function for distinct subsets of a labelled supply. -/
theorem Results.generating (S : Finset Occurrence) (t : ℝ) :
    ∑ T ∈ S.powerset, t ^ T.card = (1+t)^S.card :=
  ShiftedCofactor.generating S t

/-- A pointwise lower bound on the weight of each labelled split gives a
count bound even for nonsquarefree integers. -/
theorem Results.count_selections (F : Finset (ℕ × ℕ)) (hd : 0 < d) (hm : 0 < m)
    (hx : ∀ v ∈ F, v.1 ∣ d ∧ smooth v.1 z)
    (hy : ∀ v ∈ F, v.2 ∣ m ∧ smooth v.2 z)
    (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hw : ∀ v ∈ F, X ≤ r^order v.1*t^order v.2) :
    F.card*X ≤ (1+r)^level d z*(1+t)^level m z :=
  ShiftedCofactor.count_selections F hd hm hx hy hr ht hw

/-- Split count at the exchanged scale. -/
theorem Results.direct_count (F : Finset (ℕ × ℕ)) (hd : 0 < d) (hm : 0 < m)
    (hx : ∀ v ∈ F, v.1 ∣ d ∧ smooth v.1 z)
    (hy : ∀ v ∈ F, v.2 ∣ m ∧ smooth v.2 z)
    (hc : margin r η c) (hd' : level d z ≤ (r+η)*j) (hm' : level m z ≤ (1+η)*j)
    (ho : ∀ v ∈ F, order v.2 ≤ order v.1+1) :
    F.card ≤ exp (log r⁻¹+j-c*j) :=
  ShiftedCofactor.direct_count F hd hm hx hy hc hd' hm' ho

/-- Residual split count at separated scales. -/
theorem Results.reverse_count (F : Finset (ℕ × ℕ)) (hd : 0 < d) (hm : 0 < m)
    (hx : ∀ v ∈ F, v.1 ∣ d ∧ smooth v.1 z)
    (hy : ∀ v ∈ F, v.2 ∣ m ∧ smooth v.2 z)
    (hc : margin r η c) (hs : s ≤ j)
    (hd' : level d z ≤ (r+η)*s) (hm' : level m z ≤ (1+η)*s)
    (ho : ∀ v ∈ F, order v.1+excess r η*j ≤ (order v.2:ℝ)+1) :
    F.card ≤ exp (log r⁻¹+s-c*j) :=
  ShiftedCofactor.reverse_count F hd hm hx hy hc hs hd' hm' ho

/-- Chebyshev's estimate in exactly the multiplicative interval needed on
all three edges. The lower endpoint can be arbitrarily small. -/
theorem Results.window (S : Finset ℕ) (hX : 0 < X)
    (hs : ∀ p ∈ S, p.Prime ∧ X ≤ p ∧ (p:ℝ) ≤ 4*X) :
    ∑ p ∈ S, weight p ≤ charge :=
  ShiftedCofactor.window S hX hs

/-- Distinct prime choices weighted by their logarithms suffice, including
when the largest prime is much smaller than the number itself. -/
theorem Results.log_supply (hn : 0 < n) (hh : capped n h) :
    log n ≤ h * ∑ p ∈ n.primeFactors, log p :=
  ShiftedCofactor.log_supply hn hh

/-- Prime triples for a prefix-dependent family of intervals. -/
theorem Results.triple_bound (S : Finset Triple) (h : branching S) :
    ∑ v ∈ S, tripleWeight v ≤ charge^3 :=
  ShiftedCofactor.triple_bound S h

/-- The three-prime estimate in any root orientation. -/
theorem Results.tree_bound {q : Quad} {o : Fin 4} (S : Finset Triple)
    (hp : ∀ τ ∈ S, ∀ j, (readPrime τ j).Prime)
    (hl : ∀ τ ∈ S, legal D A (restore o q τ)) :
    ∑ τ ∈ S, tripleWeight τ ≤ charge^3 :=
  ShiftedCofactor.tree_bound S hp hl

/-- The harmonic cost after deleting three prime factors. -/
theorem Results.peel_bound {S : Finset Quad} {o : Fin 4} (hl : ∀ q ∈ S, legal D A q)
    (hc : ∀ q ∈ S, ∀ i, capped (q i) h)
    (hs : ∀ q ∈ S, X ≤ logSizes o q) :
    X*(∑ q ∈ S, mass q) ≤ (h:ℝ)^3*((∑ q ∈ reduced o S, mass q)*charge^3) :=
  ShiftedCofactor.peel_bound hl hc hs

/-- Lower bound for the product of selected logarithms. -/
theorem Results.volume {q : Quad} (hl : legal D A q) (hd : 1<D) (ha : 1<A) (hx : 2 < q 1)
    (he : 1 < scale (q 1)) (hw : 2 < residual q) :
    log D*log A/20*exp (account q) ≤ logSizes (root q) q :=
  ShiftedCofactor.volume hl hd ha hx he hw

/-- The unexchanged cofactor is nontrivial if both residuals are small.
Roughness then keeps the accounting scale above h. -/
theorem Results.account_ge {q : Quad} (hc : margin r η c) (hh : 4 ≤ h) (hh' : 4 ≤ η*h)
    (hd : 1<D) (ha : 1<A) (hq : exchange D A r η h k q) :
    h ≤ account q ∧ 2 < residual q :=
  ShiftedCofactor.account_ge hc hh hh' hd ha hq

/-- The profile of all retained exchanges yields the correct side of
the generating-function bound at the scale determined by the four factors. -/
theorem Results.scale_profile {q : Quad} (hc : margin r η c) (hh : 4 ≤ h) (hh' : 4 ≤ η*h)
    (hd : 1<D) (ha : 1<A) (hq : exchange D A r η h k q) :
    profile r η (scale (q 1)) (account q) (ceilingAt (account q)) q :=
  ShiftedCofactor.scale_profile hc hh hh' hd ha hq

/-- Complete finite exchange theorem. This bound counts all regular
quadruples, without coprimality or a comparison between D and A. -/
theorem Results.all_exchanges {S : Finset Quad} (hc : margin r η c) (hh : 4 ≤ h) (hh' : 4 ≤ η*h)
    (hd : 1<D) (ha : 1<A)
    (he : ∀ q ∈ S, exchange D A r η h k q) :
    (∑ q ∈ S, mass q) ≤ cost r c h*baseMass D A h k :=
  ShiftedCofactor.all_exchanges hc hh hh' hd ha he

/-- A genuine collision gives a reduced exchange with coprime central
factors. Neither central factor is allowed to be one. -/
theorem Results.exchange_factors (hd : 1<D) (hx : d ∈ layer D k)
    (hm' : 0<m) (hr : rival D k d m) :
    ∃ u x y v : ℕ, 0<u ∧ 1<x ∧ 1<y ∧ 0<v ∧ u*x=d ∧ y*v=m ∧
      x < 2*y ∧ y < 2*x ∧ order x=order y ∧ x.Coprime y :=
  ShiftedCofactor.exchange_factors hd hx hm' hr

/-- A dyadic upper bound on the actual collision mass after deletion
of irregular pairs. There is no size constraint relating D to A. -/
theorem Results.collisions {T : Finset (ℕ × ℕ)} (hc : margin r η c) (hh : 4 ≤ h) (hh' : 4 ≤ η*h)
    (hd : 1<D) (ha : 1<A)
    (ht : ∀ b ∈ T, b.1 ∈ layer D k ∧ (A<b.2 ∧ (b.2:ℝ)≤2*A) ∧
      regular D A r η h b.1 b.2 ∧ rival D k b.1 b.2) :
    weightPairs T ≤ cost r c h*baseMass D A h k :=
  ShiftedCofactor.collisions hc hh hh' hd ha ht

/-- The cubic price for prime powers is absorbed uniformly in the
two dyadic parameters. -/
theorem Results.cost_tends_to_zero (hc : 0<c) (r : ℝ) :
    Tendsto (cost r c) atTop (𝓝 0) :=
  ShiftedCofactor.cost_tends_to_zero hc r

/-- An elementary lower Mertens bound from the geometric product. -/
theorem Results.mertens_lower (hx : 1<X) : log (log X) ≤ primeSum X+9 :=
  ShiftedCofactor.mertens_lower hx

/-- Explicit upper bound with leading constant one. -/
theorem Results.mertens_upper (hx₀ : 1<X) (hx : 1 ≤ log X) : primeSum X ≤ log (log X)+11 :=
  ShiftedCofactor.mertens_upper hx₀ hx

/-- Uniform lower estimate in all subcritical layers. Only the weak
prime number theorem for an ordinary dyad is used. -/
theorem Results.layer_lower : ∀ᶠ D : ℝ in atTop, ∀ k : ℕ, k ≤ supply D →
    coefficient (supply D) k ≤ 16*log D*harmonicMass (layer D (k+1)) :=
  ShiftedCofactor.layer_lower

/-- Normalization of the first marginal from the new collision estimate.
The constant works for every sufficiently large dyad and all the
subcritical order layers simultaneously. -/
theorem Results.left_mass : ∀ᶠ D : ℝ in atTop, ∀ k : ℕ, k ≤ supply D →
    harmonicMass (leftBank D (k+1)) ≤
      32*exp 46*log D*harmonicMass (layer D (k+1)) :=
  ShiftedCofactor.left_mass

/-- Upper bound for the rough marginal, uniform in every sufficiently
large cofactor dyad. -/
theorem Results.right_mass (ha : ready A h) :
    harmonicMass (rightBank A h) ≤ exp 30*log A*rho h :=
  ShiftedCofactor.right_mass ha

/-- Distribution of upper-profile exceptions on the conditioned divisor
layer. No joint distribution theorem for the primes is needed. -/
theorem Results.d_profile {F : Finset ℕ} (ht : 0<η) (ht' : η<1) (hr : 0≤r) (hr' : r+η/2≤1)
    (hd : 1<D) (hx : 1≤log D) (hs : 0<supply D)
    (hk : k ≤ (r+η/2)*supply D)
    (hl : coefficient (supply D) k ≤ 16*log D*harmonicMass (layer D (k+1)))
    (hF : ∀ n ∈ F,n ∈ layer D (k+1))
    (hw : ∀ n ∈ F,(r+η)*j ≤ level n (ceilingAt j)) :
    harmonicMass F ≤ front*exp (-(perturb η)^2*j)*harmonicMass (layer D (k+1)) :=
  ShiftedCofactor.d_profile ht ht' hr hr' hd hx hs hk hl hF hw

/-- Scale-by-scale exponential bound already on a single dyad,
including the density of the rough conditioning event. -/
theorem Results.m_profile {F : Finset ℕ} (ht : 0<η) (ht' : η<1) (ha : ready A h)
    (hF : ∀ n ∈ F,inside A n ∧ rough n h)
    (hw : ∀ n ∈ F,(1+η)*j ≤ level n (ceilingAt j)) :
    harmonicMass F ≤ front*exp (-(perturb η)^2*j)*rho h :=
  ShiftedCofactor.m_profile ht ht' ha hF hw

/-- Lower tail of the total order. This estimate may be applied at
fixed h first. Its right-hand side is independent of h. -/
theorem Results.lower_order {F : Finset ℕ} (ht : 0<η) (ht' : η<1) (ha : ready A h)
    (hF : ∀ n ∈ F,inside A n ∧ rough n h)
    (hw : ∀ n ∈ F,(order n:ℝ) ≤ (1-η)*log (log A)) :
    harmonicMass F ≤ front*exp (-(perturb η)^2*log (log A)) :=
  ShiftedCofactor.lower_order ht ht' ha hF hw

/-- Lemma 5.1 with a weak comparison, any fixed exclusions (including
none), all starting scales and any layer limit less than one. -/
theorem Results.profile_limits {d₀ l v : ℕ → ℝ} {K : ℕ → ℕ} (he : experiment d₀ l v K r) (hr : 0≤r) (hr' : r<1)
    (ht : 0<η) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧
    (∀ᶠ i in atTop, ∀ h : ℕ, 0<harmonicMass (layer (d₀ i) (K i)) ∧
      harmonicMass {n ∈ layer (d₀ i) (K i) | highCount r η h n} ≤
        C*exp (-c*h)*harmonicMass (layer (d₀ i) (K i))) ∧
    ∀ (h : ℕ) (P : Finset ℕ), (∀ p ∈ P,Nat.Prime p) →
      ∀ᶠ i in atTop,0<hcount (allowed P) ⌊l i⌋₊ ⌊v i⌋₊ ∧
      hcount (fun n => allowed P n ∧ highCount 1 η h n) ⌊l i⌋₊ ⌊v i⌋₊ ≤
        C*exp (-c*h)*hcount (allowed P) ⌊l i⌋₊ ⌊v i⌋₊ :=
  ShiftedCofactor.profile_limits he hr hr' ht

/-- All rival pairs in the experiment restricted to the rough dyad.
The final term, unlike the first, tends to zero with A for fixed h. -/
theorem Results.dyadic_collisions {T : Finset (ℕ × ℕ)} (hc : margin r η c) (hd : fit D r η k) (ha : ready A h)
    (hh : 4≤h) (ht : 4≤η*h) (hx : 2*x+2 ≤ h)
    (hs : ∀ b ∈ T, b.1 ∈ layer D (k+1) ∧ b.2 ∈ sieved A h ∧ rival D (k+1) b.1 b.2) :
    weightPairs T ≤ harmonicMass (layer D (k+1))*
      (totalLoss r η c h x*rho h+front*exp (-(perturb η)^2*log (log A))) :=
  ShiftedCofactor.dyadic_collisions hc hd ha hh ht hx hs

/-- For each desired relative error and sufficiently large sieve cutoff,
all sufficiently large dyad pairs work. The bases are independent.
The assertion is uniform even for bounded positive layer orders. -/
theorem Results.uniform_collisions (hc : margin r η c) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ x : ℕ in atTop, ∃ R : ℝ, ∀ D A : ℝ, R≤D → R≤A → ∀ k : ℕ,
      (k:ℝ)+1 ≤ (r+η/4)*log (log D) →
      0<harmonicMass (layer D (k+1)) ∧
      ∀ T : Finset (ℕ × ℕ), (∀ b ∈ T,b.1 ∈ layer D (k+1) ∧
        b.2 ∈ sieved A (2*x+4) ∧ rival D (k+1) b.1 b.2) →
        weightPairs T ≤ ε*rho (2*x+4)*harmonicMass (layer D (k+1)) :=
  ShiftedCofactor.uniform_collisions hc hε

/-- Sharp comparison with the worst local shift. -/
theorem Results.survival_bounds {P : Finset ℕ} (hp : p.Prime) :
    0 ≤ artin p ∧ artin p ≤ survival P b p ∧ survival P b p ≤ 1 :=
  ShiftedCofactor.survival_bounds hp

/-- The finite conditional products decrease to their infimum. -/
theorem Results.joint_limit (P : Finset ℕ) (b : ℕ) :
    Tendsto (jointFactor P b) atTop (𝓝 (conditional P b)) :=
  ShiftedCofactor.joint_limit P b

/-- The limiting product is at least one third. -/
theorem Results.conditional_lower (P : Finset ℕ) (b : ℕ) : 1/3 ≤ conditional P b :=
  ShiftedCofactor.conditional_lower P b

/-- Natural density of the joint restriction, with no loss from
large squares. The finite discarded count is at most (N+b)/z. -/
theorem Results.natural_shift {P : Finset ℕ} (hp : ∀ p ∈ P,Nat.Prime p) (hb : 0<b) :
    Tendsto (frequency (admitted P b)) atTop (𝓝 (sieveMass P*conditional P b)) :=
  ShiftedCofactor.natural_shift hp hb

/-- Transfer valid even if the logarithmic width grows arbitrarily slowly. -/
theorem Results.window_transfer {l v : ℕ → ℝ} {Q : ℕ → Prop} {δ : ℝ} (hw : widening l v) (ht : Tendsto (frequency Q) atTop (𝓝 δ)) :
    Tendsto (fun n => hcount Q ⌊l n⌋₊ ⌊v n⌋₊/harmonicMass (band (l n) (v n)))
      atTop (𝓝 δ) :=
  ShiftedCofactor.window_transfer hw ht

/-- Lemma 7.1. The product is at least a third, uniformly in P and b. -/
theorem Results.squarefree_windows {P : Finset ℕ} {l v : ℕ → ℝ} (hp : ∀ p ∈ P,Nat.Prime p) (hb : 0<b) (hw : widening l v) :
    1/3 ≤ conditional P b ∧
    Tendsto (fun n => hcount (admitted P b) ⌊l n⌋₊ ⌊v n⌋₊ /
      hcount (allowed P) ⌊l n⌋₊ ⌊v n⌋₊) atTop (𝓝 (conditional P b)) :=
  ShiftedCofactor.squarefree_windows hp hb hw

/-- Joint recovery on a single pair of unrelated dyads. It suffices
that the order be below a bound strictly above the supplied ratio r. -/
theorem Results.dyadic_recovery (hc : margin r η c) (hb : 0<b) :
    ∃ δ R : ℝ, 0<δ ∧ 1<R ∧ ∀ D A : ℝ, R≤D → R≤A → ∀ k : ℕ,
      (k:ℝ)+1 ≤ (r+η/4)*log (log D) →
      0<harmonicMass (layer D (k+1)) ∧
      δ*harmonicMass (layer D (k+1))*harmonicMass (band A (2*A)) ≤
        weightPairs (successful D (k+1) b (band A (2*A))) :=
  ShiftedCofactor.dyadic_recovery hc hb

/-- Recovery and squarefreeness hold simultaneously with positive
probability on every widening harmonic window, uniformly below any
strictly subcritical upper ratio. No lower bound on the ratio is required. -/
theorem Results.all_windows (hr : 0<r) (hr' : r<1) (hj : J r<1) (hb : 0<b) :
    ∃ ε δ R : ℝ, 0<ε ∧ 0<δ ∧ 1<R ∧
    ∀ D U V : ℝ, R≤D → 1≤U → U≤V → R≤log (V/U) →
    ∀ k : ℕ, 0<k → k ≤ (r+ε)*log (log D) →
      0<harmonicMass (layer D k)*harmonicMass (band U V) ∧
      δ*(harmonicMass (layer D k)*harmonicMass (band U V)) ≤
        weightPairs (successful D k b (band U V)) :=
  ShiftedCofactor.all_windows hr hr' hj hb

/-- Lemma 6.1 with one absolute constant for the larger range
0 ≤ t ≤ 3/2. The upper endpoint may be included. -/
theorem Results.weighted_count {F : Finset ℕ} (hx : 3≤X) (ht : 0≤t) (ht' : t≤3/2)
    (hF : ∀ n ∈ F, X/2<n ∧ (n:ℝ) ≤ 2*X) :
    (∑ n ∈ F, t^order n/(n:ℝ)) ≤ 2*front*(log X)^(t-1) :=
  ShiftedCofactor.weighted_count hx ht ht' hF

/-- Every prescribed divisor costs at most three times its reciprocal,
uniformly in all windows of harmonic mass at least one. -/
theorem Results.divides_band {F : Finset ℕ} (hp : 0<p) (hu : 1≤U) (hv : U≤V)
    (hw : 1≤harmonicMass (band U V))
    (ht : ∀ n ∈ F,n ∈ band U V ∧ p∣n) :
    harmonicMass F ≤ 1/(p:ℝ)*(3*harmonicMass (band U V)) :=
  ShiftedCofactor.divides_band hp hu hv hw ht

/-- The cost of comparable replacements of equal total order. -/
theorem Results.replacements {F : Finset ℕ} (hx : 2<x) (he : scale x=j)
    (hF : ∀ y ∈ F,x<2*y ∧ y<2*x ∧ order y=order x) :
    harmonicMass F ≤ 2*front*exp (-(j:ℝ)/2)*2^order x :=
  ShiftedCofactor.replacements hx he hF

/-- One-sided estimate at a prescribed scale. -/
theorem Results.sparse_shell {F : Finset ℕ} (hd : 0<d) (hl : (level d (ceilingAt j):ℝ) ≤ 3/8*j)
    (hu : 1≤U) (hv : U≤V) (hw : 1≤harmonicMass (band U V))
    (ht : ∀ m ∈ F,m ∈ band U V ∧ ∃ x, (2<x ∧ x∣d ∧ scale x=j) ∧
      ∃ y, y∣m ∧ x<2*y ∧ y<2*x ∧ order y=order x) :
    harmonicMass F ≤ 6*front*exp (-(j:ℝ)/20)*harmonicMass (band U V) :=
  ShiftedCofactor.sparse_shell hd hl hu hv hw ht

/-- One-sided estimate over all scales. -/
theorem Results.conditioned_sparse {F : Finset ℕ} (hc : margin (1/16) η c)
    (hd : 1<D) (hy : d ∈ layer D k) (hr : rough d h) (he : usual (1/16) η h d)
    (hu : 1≤U) (hv : U≤V) (hw : 1≤harmonicMass (band U V))
    (ht : ∀ m ∈ F, m ∈ band U V ∧ rival D k d m) :
    harmonicMass F ≤ residualLoss h*harmonicMass (band U V) :=
  ShiftedCofactor.conditioned_sparse hc hd hy hr he hu hv hw ht

/-- Sparse endpoint in Theorem 1.2, for all widening windows.
The collision probability tends to zero without a sieve condition. -/
theorem Results.sparse_recovery {d₀ l v : ℕ → ℝ} {K : ℕ → ℕ} (he : experiment d₀ l v K 0) :
    (∀ᶠ i in atTop, 0<normalizer (d₀ i) (l i) (v i) (K i)) ∧
    Tendsto (fun i => risk (d₀ i) (l i) (v i) (K i)) atTop (𝓝 0) :=
  ShiftedCofactor.sparse_recovery he

/-- Sequential version of the simultaneous recovery and squarefree
statement. The endpoint r=0 is included. -/
theorem Results.positive_recovery {d₀ l v : ℕ → ℝ} {K : ℕ → ℕ} (he : experiment d₀ l v K r)
    (hr : 0≤r) (hr' : r<1) (hj : J r<1) (hb : 0<b) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ i in atTop,
      0<normalizer (d₀ i) (l i) (v i) (K i) ∧
      δ*normalizer (d₀ i) (l i) (v i) (K i) ≤
        weightPairs (successful (d₀ i) (K i) b (band (l i) (v i))) :=
  ShiftedCofactor.positive_recovery he hr hr' hj hb

/-- The half layer on every widening window. This includes the example
with lower endpoint D and width log log D in Section 7. -/
theorem Results.half_layer {d₀ l v : ℕ → ℝ} {K : ℕ → ℕ}
    (he : experiment d₀ l v K (1/2)) (hb : 0<b) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ i in atTop,
      0<normalizer (d₀ i) (l i) (v i) (K i) ∧
      δ*normalizer (d₀ i) (l i) (v i) (K i) ≤
        weightPairs (successful (d₀ i) (K i) b (band (l i) (v i))) :=
  ShiftedCofactor.half_layer he hb

/-- Unconditional squarefree density from the real Euler product. -/
theorem Results.basel_conditional (b : ℕ) : conditional ∅ b = 6/π^2 :=
  ShiftedCofactor.basel_conditional b

/-- On a sampled factorization the absence of a rival is exactly uniqueness. -/
theorem Results.uniqueness (hd : d ∈ layer D k) :
    (∃! x, x ∈ layer D k ∧ x∣d*m) ↔ ¬rival D k d m :=
  ShiftedCofactor.uniqueness hd

/-- The explicit detector is an admissible product test. -/
theorem Results.decoder_bounded {Z : ℕ → ℂ} {Q : ℕ → Prop} (hz : supportedLabel Z Q) : boundedTest (decoder D k Z) :=
  ShiftedCofactor.decoder_bounded hz

/-- Exact contribution of the explicit detector, with zero contribution
from every product outside the unique, supported part. -/
theorem Results.decoder_value {Z : ℕ → ℂ} {Q : ℕ → Prop} {G : Finset ℕ} (hz : supportedLabel Z Q) :
    moment D k G Z (decoder D k Z) = (weightPairs (recognized D k G Q) : ℂ) :=
  ShiftedCofactor.decoder_value hz

/-- Even with complex product tests the defect from perfect knowledge is at most the collision probability. -/
theorem Results.support_defect {Z : ℕ → ℂ} {Q : ℕ → Prop} (hz : supportedLabel Z Q) (hp : 0<normalizer D U V k) :
    hcount Q ⌊U⌋₊ ⌊V⌋₊/harmonicMass (band U V)-risk D U V k ≤ optimum D U V k Z :=
  ShiftedCofactor.support_defect hz hp

/-- A common positive correlation bound for both shifted signs.
The layer ratio may be zero, and no cofactor-window regime is imposed. -/
theorem Results.positive_signs {d₀ l v : ℕ → ℝ} {K : ℕ → ℕ} (he : experiment d₀ l v K r)
    (hr : 0≤r) (hr' : r<1) (hj : J r<1) (hb : 0<b) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ i in atTop,
      δ ≤ optimum (d₀ i) (l i) (v i) (K i) (lambdaLabel b) ∧
      δ ≤ optimum (d₀ i) (l i) (v i) (K i) (muLabel b) :=
  ShiftedCofactor.positive_signs he hr hr' hj hb

/-- Exact optimal sparse limits of Theorem 1.2(3), including optimization
over all complex product tests of modulus at most one. -/
theorem Results.sparse_signs {d₀ l v : ℕ → ℝ} {K : ℕ → ℕ} (he : experiment d₀ l v K 0) (hb : 0<b) :
    Tendsto (fun i => optimum (d₀ i) (l i) (v i) (K i) (lambdaLabel b)) atTop (𝓝 1) ∧
    Tendsto (fun i => optimum (d₀ i) (l i) (v i) (K i) (muLabel b)) atTop (𝓝 (6/π^2)) :=
  ShiftedCofactor.sparse_signs he hb

/-- Deterministic simultaneous form of the fourth-moment inequality. -/
theorem Results.choose_phases (N J : Finset ℕ) (u : ℕ → ℕ → ℂ) :
    ∃ z : ℕ → ℂ, (∀ j,‖z j‖=1) ∧
    ∑ n ∈ N, √(∑ j ∈ J, ‖u n j‖^2) ≤
      √2 * ∑ n ∈ N, ‖∑ j ∈ J,z j*u n j‖ :=
  ShiftedCofactor.choose_phases N J u

/-- The matrix norm bounds the average row Euclidean norm. -/
theorem Results.row_energy {N E : Finset ℕ} {Y : ℕ → ℕ → ℂ} {R : ℝ} (hc : cutBound N E Y R) :
    ∑ n ∈ N, √(∑ d ∈ E, ‖Y n d‖^2) ≤ √2*R :=
  ShiftedCofactor.row_energy hc

/-- The reciprocal square root moment from Corollary 4.2. -/
theorem Results.inverse_moment {N E : Finset ℕ} {Y : ℕ → ℕ → ℂ} {R : ℝ} {B : ℕ → Finset ℕ} {w : ℕ → ℝ} (hc : cutBound N E Y R) (hu : uniformFibres N E Y B w) :
    ∑ n ∈ N,w n*√(B n).card ≤ √2*R :=
  ShiftedCofactor.inverse_moment hc hu

/-- Both the small-fibre probability and the optimal success of a list
before side information tend to zero with the unassisted norm. -/
theorem Results.multiplicity {N E : Finset ℕ} {Y : ℕ → ℕ → ℂ} {R : ℝ} {B : ℕ → Finset ℕ} {w : ℕ → ℝ} (hc : cutBound N E Y R) (hu : uniformFibres N E Y B w) (s : ℕ) :
    (∑ n ∈ N with (B n).card≤s,w n*(B n).card) ≤
      (∑ n ∈ N,w n*(min s (B n).card:ℕ)) ∧
    (∑ n ∈ N,w n*(min s (B n).card:ℕ)) ≤ √(2*s)*R :=
  ShiftedCofactor.multiplicity hc hu s

/-- All exponential tilts, before specializing the list inequality. -/
theorem Results.list_variational {B A : ℕ → Finset ℕ} {q : ℕ → ℝ} {r : ℕ → ℕ → ℝ} {s : ℕ} {δ P I : ℝ} {α : ℝ} (he : listExperiment B A q r s δ P I)
    (ha : 1≤α) (hd : 0<δ) :
    P*log α ≤ I+log (1+(α-1)*δ) :=
  ShiftedCofactor.list_variational he ha hd

/-- Corollary 4.2 with a smaller remainder than log 2. -/
theorem Results.list_information {B A : ℕ → Finset ℕ} {q : ℕ → ℝ} {r : ℕ → ℕ → ℝ} {s : ℕ} {δ P I : ℝ} (he : listExperiment B A q r s δ P I)
    (hd : 0<δ) (hd' : δ≤1) :
    P*log (1/δ) ≤ I+log (2-δ) ∧ P*log (1/δ) ≤ I+log 2 :=
  ShiftedCofactor.list_information he hd hd'

/-- Countable observations, every positive-mass list guaranteed correct. -/
theorem Results.guaranteed_information {B A : ℕ → Finset ℕ} {q : ℕ → ℝ} {r : ℕ → ℕ → ℝ} {s : ℕ} {δ P I : ℝ} (he : listExperiment B A q r s δ P I)
    (hh : ∀ k,0<q k → (∑ i ∈ A k,r k i)=1) {C : ℝ}
    (hc : HasSum (fun k => q k*log (((B k).card:ℝ)/(min s (B k).card:ℕ))) C) :
    C≤I :=
  ShiftedCofactor.guaranteed_information he hh hc

/-- A channel with only M equiprobable reports on a fibre of size M
attains the exact information lower bound for certain recovery. -/
theorem Results.optimal_lists {F : Finset ℕ} (hf : F.Nonempty) (hs : 0<s) :
    ∃ (A : ℕ → Finset ℕ) (r : ℕ → ℕ → ℝ),
      (∀ z ∈ F,A z ⊆ F ∧ (A z).card≤s ∧ posterior F (r z) ∧
        (∑ i ∈ A z,r z i)=1 ∧
        information F (r z)=log ((F.card:ℝ)/(min s F.card:ℕ))) ∧
      ∀ i ∈ F, (∑ z ∈ F, r z i)/(F.card:ℝ)=1/F.card :=
  ShiftedCofactor.optimal_lists hf hs

/-- Countable alphabets and arbitrary complex tests of the observed pair. -/
theorem Results.disclosure {N E : Finset ℕ} {Y : ℕ → ℕ → ℂ} {w K : ℕ → ℕ → ℝ} {a : ℕ → ℂ} {T : ℕ → ℕ → ℂ} (hw : dominated N E Y w) (hk : channel E K)
    (ha : boundedTest a) (ht : ∀ n ∈ N,boundedTest (T n)) :
    ‖∑ n ∈ N, ∑' j, report E Y K a n j*T n j‖ ≤ messageValue N E Y K a :=
  ShiftedCofactor.disclosure hw hk ha ht

/-- Proposition 4.3. The retained sets may vary with the row and need
not consist of the most likely symbols. -/
theorem Results.top_messages {N E : Finset ℕ} {Y : ℕ → ℕ → ℂ} {R : ℝ} {w K : ℕ → ℕ → ℝ} {a : ℕ → ℂ} {F₀ : ℕ → Finset ℕ} {L : ℕ} (hc : cutBound N E Y R) (hw : dominated N E Y w)
    (hk : channel E K) (ha : boundedTest a) (hf : ∀ n ∈ N,(F₀ n).card≤L) :
    messageValue N E Y K a ≤ √(2*L)*R+
      ∑ n ∈ N, ((∑ d ∈ E,w n d)-∑ j ∈ F₀ n,joint E w K n j) :=
  ShiftedCofactor.top_messages hc hw hk ha hf

/-- A variational cost for prediction. No fixed list length and no
tail estimate on the message alphabet are needed. -/
theorem Results.message_entropy {N E : Finset ℕ} {Y : ℕ → ℕ → ℂ} {R : ℝ} {w K : ℕ → ℕ → ℝ} {a : ℕ → ℂ} {H : ℝ} (hc : cutBound N E Y R) (hw : dominated N E Y w)
    (hk : channel E K) (ha : boundedTest a) (hh : entropyBound N E w K H) (ht : 0<t) :
    2*(1+log t)*messageValue N E Y K a ≤ H+2*t*(√2*R) :=
  ShiftedCofactor.message_entropy hc hw hk ha hh ht

/-- Optimized bound. To retain a fixed nonzero predictive value,
conditional entropy must grow at least logarithmically in inverse norm. -/
theorem Results.message_cost {N E : Finset ℕ} {Y : ℕ → ℕ → ℂ} {R : ℝ} {w K : ℕ → ℕ → ℝ} {a : ℕ → ℂ} {H : ℝ} (hc : cutBound N E Y R) (hw : dominated N E Y w)
    (hk : channel E K) (ha : boundedTest a) (hh : entropyBound N E w K H) (hr : 0<R) :
    2*messageValue N E Y K a*log (messageValue N E Y K a/(√2*R)) ≤ H :=
  ShiftedCofactor.message_cost hc hw hk ha hh hr

/-- Entropy may increase along the sequence. In applications G is
any diverging lower bound for the reciprocal unassisted norm. -/
theorem Results.message_decay (G H M : ℕ → ℝ) (hg : Tendsto G atTop atTop)
    (hh : Tendsto (fun i => H i/log (G i)) atTop (𝓝 0))
    (hm : ∀ᶠ i in atTop,0≤M i ∧ 2*(1+log (G i))*M i ≤ H i+2*G i*(√2*(1/G i))) :
    Tendsto M atTop (𝓝 0) :=
  ShiftedCofactor.message_decay G H M hg hh hm

/-- In the matrix setting the coefficient two in front of log(1/R)
cannot be increased. This example makes no assertion of arithmetic
sharpness for the restricted family of divisor matrices. -/
theorem Results.sharp_message (hm : 0<m) :
    ∃ (Y : ℕ → ℕ → ℂ) (w K : ℕ → ℕ → ℝ),
    cutBound (range m) (range m) Y (1/√m) ∧ dominated (range m) (range m) Y w ∧
    channel (range m) K ∧ (∑ n ∈ range m,∑ d ∈ range m,w n d)=1 ∧
    entropyBound (range m) (range m) w K (log m) ∧
    messageValue (range m) (range m) Y K (fun _ => 1) = 1 :=
  ShiftedCofactor.sharp_message hm

/-- Uniform Gram bound on the active allocations, including the
common bounded multiplier and coefficients of Proposition 3.1. -/
theorem Results.allocation_transfer {N J : Finset ℕ} {b : ℕ → ℝ} {u : ℕ → ℕ → ℂ} {ε : ℝ} {x y : ℕ → ℂ} (hb : ∀ n ∈ N,0≤b n) (hx : ∀ i ∈ J,boundedTest (u i))
    (he : ∀ i ∈ J,∀ j ∈ J,i≠j → ‖pairing N b (u i) (u j)‖≤ε)
    (hε : 0≤ε) (hc : boundedTest x) (ht : boundedTest y) :
    ‖∑ n ∈ N,(b n:ℂ)*y n*(∑ i ∈ J,x i*u i n)‖^2 ≤
      (∑ n ∈ N,b n)*((J.card:ℝ)*((∑ n ∈ N,b n)+J.card*ε)) :=
  ShiftedCofactor.allocation_transfer hb hx he hε hc ht

/-- Proposition 3.1, the complete first moment. The weights may be
arbitrary nonnegative functions of (product, order). Tonelli permits
an arbitrary countable set of allocations with no truncation. -/
theorem Results.allocation_moment (T : Set (ℕ × ℕ)) (W : ℕ × ℕ → ℝ≥0∞) :
    (∫⁻ x : ℝ, ∑' g,W g*allocation T g x) =
      ENNReal.ofReal (log 2) * ∑' p : ℕ × ℕ, if p ∈ T then W (p.1*p.2,order p.1) else 0 :=
  ShiftedCofactor.allocation_moment T W

/-- At the critical ratio, summing over every order on the good
support costs only the geometric factor 1/(1-r). -/
theorem Results.support_price (S : Finset ℕ) {r B : ℝ} (hr : 0≤r) (hr' : r<1)
    (hb : 0≤B) (hs : ∀ j ∈ S,r^j≤B) :
    ∑ j ∈ S,r^j ≤ B/(1-r) :=
  ShiftedCofactor.support_price S hr hr' hb hs

/-- A centred standardized block with fourth moment at most four
has a right tail of probability at least 1/32 beyond 1/4. -/
theorem Results.block_probability (S : Finset ℕ) (p x : ℕ → ℝ)
    (hp : ∀ i ∈ S,0≤p i) (ht : ∑ i ∈ S,p i=1)
    (hm : ∑ i ∈ S,p i*x i=0) (hv : ∑ i ∈ S,p i*(x i)^2=1)
    (hk : ∑ i ∈ S,p i*(x i)^4≤4) :
    1/32 ≤ ∑ i ∈ S with 1/4<x i,p i :=
  ShiftedCofactor.block_probability S p x hp ht hm hv hk

/-- Fourth moments accumulate with coefficient three in the variance
squared, up to the individual fourth-moment contributions. -/
theorem Results.kurtosis (V K v w : ℕ → ℝ)
    (hv : V 0=0) (hk : K 0=0)
    (hs : ∀ i,V (i+1)=V i+v i)
    (ht : ∀ i,K (i+1)=K i+6*V i*v i+w i) (n : ℕ) :
    K n≤3*V n^2+∑ i ∈ range n,w i :=
  ShiftedCofactor.kurtosis V K v w hv hk hs ht n

end
end ShiftedCofactor
end
