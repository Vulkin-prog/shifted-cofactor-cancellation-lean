module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.NumberTheory.ZetaValues

/-!
# Uniform recovery below the multiplicity threshold

The independent statement file uses Mathlib only.
-/

open Finset Filter Real MeasureTheory
open ArithmeticFunction (liouville moebius)
open scoped Classical Topology ComplexConjugate ENNReal
noncomputable section
namespace ShiftedCofactor
@[expose] public section
variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y D A U V η c : ℝ}

/-- The prime and the zero-based occurrence number in a factorization. -/
abbrev Occurrence := Σ _ : ℕ, ℕ

/-- All prime labels, including repeated occurrences. -/
def labels (n : ℕ) : Finset Occurrence :=
  n.primeFactors.sigma (fun p => range (n.factorization p))

/-- Unrestricted order, including multiplicity. -/
abbrev order (n : ℕ) : ℕ := ArithmeticFunction.cardFactors n

/-- Available labels up to a given cutoff. -/
def small (n z : ℕ) := (labels n).filter (fun i => i.1 ≤ z)

/-- The truncated order. -/
abbrev level (n z : ℕ) := (small n z).card

/-- All prime factors of n lie below the specified cutoff, inclusively. -/
def smooth (n z : ℕ) := ∀ p ∈ n.primeFactors, p ≤ z

/-- Growth rate at the multiplicity threshold. -/
def J (r : ℝ) := (1+r)*log (1+r)-r*log r

/-- Lower bound for the excess order on the unexchanged side. -/
def excess (r η : ℝ) := 1-r-3*η

/-- Rate at the exchange scale. -/
def directRate (r η : ℝ) := (r+η)*log (1+r⁻¹)+(1+η)*log (1+r)

/-- Rate at the residual scale after charging the order difference. -/
def reverseRate (r η : ℝ) :=
  (r+η)*log (1+r)+(1+η)*log (1+r⁻¹)-excess r η * log r⁻¹

/-- One positive margin for both estimates and for the separation of scales. -/
def margin (r η c : ℝ) :=
  0 < r ∧ r < 1 ∧ 0 < η ∧ 0 < c ∧ 0 < excess r η ∧ directRate r η ≤ 1-c ∧
    reverseRate r η ≤ 1-c ∧ c ≤ excess r η*log r⁻¹

/-- A finite upper bound for the sum of log p / p on any factor-four window. -/
def charge := 4*log 4

/-- Prime removal weight. -/
def weight (p : ℕ) := log p / p

/-- No prime divides n to exponent strictly greater than h. -/
def capped (n h : ℕ) := ∀ p ∈ n.primeFactors, n.factorization p ≤ h

/-- A triple of chosen primes, ordered by their order of exposure. -/
abbrev Triple := ℕ × ℕ × ℕ

/-- Product weight for three selected primes. -/
def tripleWeight (v : Triple) := weight v.1*(weight v.2.1*weight v.2.2)

/-- Index a triple by 0, 1 or 2. -/
def readPrime (v : Triple) (i : Fin 3) :=
  if i=0 then v.1 else if i=1 then v.2.1 else v.2.2

/-- At a fixed prefix the next primes occupy an interval of ratio at most four. -/
def branching (S : Finset Triple) :=
  (∀ v ∈ S, ∀ i, (readPrime v i).Prime) ∧
  ∀ v ∈ S, ∀ w ∈ S, ∀ i, (∀ j < i, readPrime v j=readPrime w j) → readPrime v i ≤ 4*readPrime w i

/-- Four factors in path order u, x, y, v. -/
abbrev Quad := Fin 4 → ℕ

/-- First sampled factor d. -/
def leftProd (q : Quad) := q 0*q 1

/-- Second sampled factor m. -/
def rightProd (q : Quad) := q 2*q 3

/-- Joint harmonic mass before normalization. -/
def mass (q : Quad) : ℝ := 1/((leftProd q:ℝ)*rightProd q)

/-- The path constraints retaining both dyadic windows. -/
def legal (D A : ℝ) (q : Quad) :=
  (∀ i, 0 < q i) ∧ (D < leftProd q ∧ (leftProd q:ℝ) ≤ 2*D) ∧
  (A < rightProd q ∧ (rightProd q:ℝ) ≤ 2*A) ∧
  q 1 < 2*q 2 ∧ q 2 < 2*q 1

/-- Non-root vertices ordered so that each touches an already known vertex. -/
def walk (o : Fin 4) : Fin 3 → Fin 4 :=
  if o=0 then ![1,2,3] else if o=1 then ![0,2,3] else if o=2 then ![1,0,3] else ![2,1,0]

/-- The local multiplier is one at the root and the corresponding prime elsewhere. -/
def factor (o : Fin 4) (τ : Triple) (i : Fin 4) :=
  if i=walk o 0 then τ.1 else if i=walk o 1 then τ.2.1 else if i=walk o 2 then τ.2.2 else 1

/-- Reinsertion of three primes. -/
def restore (o : Fin 4) (q : Quad) (τ : Triple) : Quad :=
  fun i => q i*factor o τ i

/-- One divisor prime for each non-root factor. Repetitions between factors are allowed. -/
def choices (o : Fin 4) (q : Quad) :=
  (q (walk o 0)).primeFactors ×ˢ
    ((q (walk o 1)).primeFactors ×ˢ (q (walk o 2)).primeFactors)

/-- Remove exactly one copy of the selected prime. -/
def peel (o : Fin 4) (q : Quad) (τ : Triple) : Quad := fun i => q i / factor o τ i

/-- Product of the three logarithmic sizes, before removing the primes. -/
def logSizes (o : Fin 4) (q : Quad) :=
  log (q (walk o 0))*log (q (walk o 1))*log (q (walk o 2))

/-- The domain of the prime-removal map. -/
def cuts (o : Fin 4) (S : Finset Quad) : Finset (Σ _ : Quad, Triple) :=
  S.sigma (choices o)

/-- All reduced factorizations that actually arise. -/
def reduced (o : Fin 4) (S : Finset Quad) :=
  (cuts o S).image (fun z => peel o z.1 z.2)

/-- At the large scale retain the exchanged divisors. At a smaller scale
retain the residual divisors. -/
def pickSide (j s : ℕ) (q : Quad) :=
  if s=j then (q 1,q 2) else (q 0,q 3)

/-- Conditions before removal. The bounds on the two profile counts
refer only to the chosen scale. -/
def profile (r η : ℝ) (j s z : ℕ) (q : Quad) :=
  level (leftProd q) z ≤ (r+η)*s ∧ level (rightProd q) z ≤ (1+η)*s ∧
  smooth (pickSide j s q).1 z ∧ smooth (pickSide j s q).2 z ∧
  (s=j → order (q 1)=order (q 2)) ∧
  (s≠j → order (q 0)+excess r η*j ≤ (order (q 3):ℝ))

/-- Harmonic mass of a finite set of positive integers. -/
def harmonicMass (F : Finset ℕ) := ∑ n ∈ F, 1/(n:ℝ)

/-- Main integer shell of the exchanged factor, with exp j ≤ log x. -/
def scale (x : ℕ) := ⌊log (log (x:ℝ))⌋₊

/-- Prime cutoff at each scale, including both endpoints. -/
def ceilingAt (j : ℕ) := ⌊2*exp (exp ((j:ℝ)+1))⌋₊

/-- Scale of the larger residual, capped at the exchange scale. -/
def residual (q : Quad) := max (q 0) (q 3)

/-- The smaller accounting scale equals the exchange scale if possible. -/
def account (q : Quad) := min (scale (q 1)) (scale (residual q))

/-- Root the path according to the two residual sizes. -/
def root (q : Quad) : Fin 4 :=
  let E := exp (scale (q 1))
  if E ≤ log (q 0) then if E ≤ log (q 3) then 2 else 3
  else if E ≤ log (q 3) then 0 else if q 0 ≤ q 3 then 0 else 3

/-- Roughness of the cofactor, expressed on nontrivial divisors. -/
def rough (m h : ℕ) :=
  ∀ n, n ∣ m → 1<n → log 2 + exp h < log n

/-- Restrictions on the two original integers. No choice of competitor
enters these restrictions. -/
def regular (D A r η : ℝ) (h d m : ℕ) :=
  rough m h ∧ capped d h ∧ capped m h ∧
  (∀ s ≥ h, level d (ceilingAt s) ≤ (r+η)*s ∧ level m (ceilingAt s) ≤ (1+η)*s) ∧
  order d ≤ (r+η)*log (log D) ∧ (1-η)*log (log A) ≤ order m

/-- The class of exchanges still to be counted on a single pair of dyads. -/
def exchange (D A r η : ℝ) (h k : ℕ) (q : Quad) :=
  legal D A q ∧ regular D A r η h (leftProd q) (rightProd q) ∧
  order (leftProd q)=k ∧ order (q 1)=order (q 2) ∧ 1<q 2

/-- The two order layers left after the three deletions. -/
def leftBank (D : ℝ) (k : ℕ) :=
  {n ∈ Ioc 0 ⌊2*D⌋₊ | order n+1=k ∨ order n+2=k}

/-- All rough integers up to the top of the cofactor dyad. -/
def rightBank (A : ℝ) (h : ℕ) := {n ∈ Ioc 0 ⌊2*A⌋₊ | rough n h}

/-- Product of the two harmonic masses with the dyadic log factors removed. -/
def baseMass (D A : ℝ) (h k : ℕ) :=
  harmonicMass (leftBank D k)*harmonicMass (rightBank A h)/(log D*log A)

/-- Cost remaining after summing over roots and both scales. -/
def cost (r c : ℝ) (h : ℕ) : ℝ :=
  80*charge^3*r⁻¹*(2/c+1)*(1-exp (-(c/4)))⁻¹*((h:ℝ)^3*exp (-(c/4)*h))

/-- First-factor population in a dyad, at specified order. -/
def layer (D : ℝ) (k : ℕ) := {n ∈ Ioc ⌊D⌋₊ ⌊2*D⌋₊ | order n=k}

/-- A second candidate, whether or not its cofactor fits the window. -/
def rival (D : ℝ) (k d m : ℕ) :=
  ∃ e ∈ layer D k, e ∣ d*m ∧ e ≠ d

/-- Total unnormalized probability of a set of representations. -/
def weightPairs (T : Finset (ℕ × ℕ)) := ∑ b ∈ T, 1/((b.1:ℝ)*b.2)

/-- The truncated reciprocal prime sum. -/
def primeSum (X : ℝ) := harmonicMass ⌊X⌋₊.primesLE

/-- All positive integers up to a cutoff, on a single order layer. -/
def packet (N k : ℕ) := {n ∈ Ioc 0 N | order n=k}

/-- The factorial main term for reciprocal sums on a layer. -/
def coefficient (L : ℝ) (k : ℕ) := L^k / k.factorial

/-- The log-log scale for the lower estimate. -/
def supply (D : ℝ) := primeSum (exp (log D/16))

/-- Membership in a dyad with real endpoints. -/
def inside (X : ℝ) (n : ℕ) := X<n ∧ (n:ℝ)≤2*X

/-- Chernoff perturbation, used with opposite signs for the two tails. -/
def perturb (η : ℝ) := η/8

/-- Fixed, absolute loss in the mean-value estimates. -/
def front := 192*charge*exp 60

/-- Small primes forbidden at fixed resolution h. -/
def barred (h : ℕ) := ⌊2*exp (exp (h:ℝ))⌋₊.primesLE

/-- Exact product for the probability of passing the finite sieve. -/
def rho (h : ℕ) := ∏ p ∈ barred h, (1-1/(p:ℝ))

/-- The sieve on a general finite set of primes. -/
def allowed (P : Finset ℕ) (m : ℕ) := ∀ p ∈ P,¬p ∣ m

/-- A cofactor dyad large enough to contain every excluded prime. -/
def ready (A : ℝ) (h : ℕ) := 1<A ∧ 1≤log A ∧ exp (exp (h:ℝ)) ≤ A

/-- The admissible prime supply for the right side. -/
def goodPrimes (A : ℝ) (h : ℕ) := ⌊2*A⌋₊.primesLE \ barred h

/-- Regularity of a single integer at and above the first scale. -/
def usual (r η : ℝ) (h n : ℕ) :=
  capped n h ∧ ∀ j ≥ h, level n (ceilingAt j) ≤ (r+η)*j

/-- Error from the two tails common to the two populations. -/
def discarded (η : ℝ) (h x : ℕ) :=
  front*(exp (-(perturb η)^2*h)*(1-exp (-(perturb η)^2))⁻¹+3*(6/7)^x)

/-- Conditions on the divisor layer alone. The order is k+1. -/
def fit (D r η : ℝ) (k : ℕ) :=
  1<D ∧ 1≤log D ∧ 0<supply D ∧ k ≤ (r+η/2)*supply D ∧
  (k:ℝ)+1 ≤ (r+η)*log (log D) ∧
  coefficient (supply D) k ≤ 16*log D*harmonicMass (layer D (k+1)) ∧
  harmonicMass (leftBank D (k+1)) ≤ 32*exp 46*log D*harmonicMass (layer D (k+1))

/-- The entire rough cofactor population on one dyad. -/
def sieved (A : ℝ) (h : ℕ) :=
  {n ∈ Ioc ⌊A⌋₊ ⌊2*A⌋₊ | rough n h}

/-- Upper error multiplying the rough density. -/
def totalLoss (r η c : ℝ) (h x : ℕ) :=
  discarded η h x*(12*charge*exp 30+1)+cost r c h*(32*exp 46*exp 30)

/-- Number of accepted representatives between zero and N minus one. -/
def hits (N : ℕ) (P : ℕ → Prop) := #{n ∈ range N | P n}

/-- Conditional probability of a squarefree shift at one prime. -/
def survival (P : Finset ℕ) (b p : ℕ) : ℝ :=
  if p ∈ P then if p ∣ b then 1 else 1-1/((p:ℝ)*(p-1:ℝ))
  else 1-1/(p:ℝ)^2

/-- Finite approximation to the conditional squarefree density. -/
def jointFactor (P : Finset ℕ) (b z : ℕ) :=
  ∏ p ∈ z.primesLE,survival P b p

/-- Worst local factor, attained when the prime is sieved and does not
divide the shift. -/
def artin (p : ℕ) := 1-1/((p:ℝ)*(p-1:ℝ))

/-- The exact joint event. -/
def admitted (P : Finset ℕ) (b n : ℕ) := allowed P n ∧ Squarefree (n+b)

/-- Unconditional probability of passing the original sieve. -/
def sieveMass (P : Finset ℕ) := ∏ p ∈ P, (1-1/(p:ℝ))

/-- The infinite product in Lemma 7.1, defined as the infimum of
its decreasing cutoffs. -/
def conditional (P : Finset ℕ) (b : ℕ) := ⨅ z : ℕ, jointFactor P b z

/-- Counting probability up to the endpoint, including a possible
zero term of vanishing weight. -/
def frequency (Q : ℕ → Prop) (N : ℕ) := (hits (N+1) Q:ℝ)/N

/-- Harmonic mass of a predicate on an arbitrary half-open integer interval. -/
def hcount (Q : ℕ → Prop) (a b : ℕ) := harmonicMass {n ∈ Ioc a b | Q n}

/-- Integer support of the half-open real window. -/
def band (U V : ℝ) := Ioc ⌊U⌋₊ ⌊V⌋₊

/-- Widening with no restriction on relative growth. -/
def widening (l v : ℕ → ℝ) :=
  (∀ᶠ n in atTop,1≤l n ∧ l n≤v n) ∧ Tendsto (fun n => log (v n/l n)) atTop atTop

/-- Pairs with an unambiguous divisor and a nonzero Möbius label. -/
def successful (D : ℝ) (k b : ℕ) (G : Finset ℕ) :=
  {t ∈ layer D k ×ˢ G | ¬rival D k t.1 t.2 ∧ Squarefree (t.2+b)}

/-- Conditional cost for a typical divisor without small primes. -/
def residualLoss (h : ℕ) :=
  6*front*exp (-(h:ℝ)/20)*(1-exp (-(1:ℝ)/20))⁻¹

/-- All pairs with a competing divisor, including competitors whose
own cofactor lies outside the window. -/
def ambiguous (D : ℝ) (k : ℕ) (G : Finset ℕ) :=
  {t ∈ layer D k ×ˢ G | rival D k t.1 t.2}

/-- Probability of a collision under the experiment in the article. -/
def risk (D U V : ℝ) (k : ℕ) :=
  weightPairs (ambiguous D k (band U V)) /
    (harmonicMass (layer D k)*harmonicMass (band U V))

/-- The article's asymptotic experiment, along an arbitrary sequence. -/
def experiment (d₀ l v : ℕ → ℝ) (K : ℕ → ℕ) (r : ℝ) :=
  Tendsto d₀ atTop atTop ∧ widening l v ∧
  (∀ᶠ i in atTop,0<K i) ∧
    Tendsto (fun i => (K i:ℝ)/log (log (d₀ i))) atTop (𝓝 r)

/-- Total mass before normalization. -/
def normalizer (D U V : ℝ) (k : ℕ) := harmonicMass (layer D k)*harmonicMass (band U V)

/-- A detector that abstains when there is no unique admissible divisor. -/
def decoder (D : ℝ) (k : ℕ) (Z : ℕ → ℂ) (n : ℕ) :=
  if h : ∃! d, d ∈ layer D k ∧ d∣n then conj (Z (n/h.exists.choose)) else 0

/-- Complex product tests are allowed. -/
def boundedTest (T : ℕ → ℂ) := ∀ n, ‖T n‖ ≤ 1

/-- The support determines the modulus of a possibly complex label. -/
def supportedLabel (Z : ℕ → ℂ) (Q : ℕ → Prop) :=
  ∀ m, ‖Z m‖ = if Q m then 1 else 0

/-- Pairs recovered uniquely and lying in the support of the label. -/
def recognized (D : ℝ) (k : ℕ) (G : Finset ℕ) (Q : ℕ → Prop) :=
  {t ∈ layer D k ×ˢ G | ¬rival D k t.1 t.2 ∧ Q t.2}

/-- Unnormalized signed moment under an arbitrary product test. -/
def moment (D : ℝ) (k : ℕ) (G : Finset ℕ) (Z T : ℕ → ℂ) :=
  ∑ t ∈ layer D k ×ˢ G, ((1/((t.1:ℝ)*t.2):ℝ):ℂ)*(Z t.2*T (t.1*t.2))

/-- Best normalized absolute correlation of a label with the product. -/
def optimum (D U V : ℝ) (k : ℕ) (Z : ℕ → ℂ) :=
  sSup {a : ℝ | ∃ T, boundedTest T ∧
    ‖moment D k (band U V) Z T‖/normalizer D U V k = a}

/-- Liouville sign shifted on the cofactor. -/
def lambdaLabel (b m : ℕ) : ℂ := liouville (m+b)

/-- Möbius sign shifted on the cofactor. -/
def muLabel (b m : ℕ) : ℂ := moebius (m+b)

/-- Failure at any scale from h onwards, with a weak inequality. -/
def highCount (r η : ℝ) (h n : ℕ) : Prop :=
  ∃ j ≥ h,(r+η)*j ≤ level n (ceilingAt j)

/-- Upper bound for the norm of a complex matrix tested against
independent divisor coefficients and product tests. -/
def cutBound (N E : Finset ℕ) (Y : ℕ → ℕ → ℂ) (R : ℝ) :=
  ∀ a T : ℕ → ℂ, boundedTest a → boundedTest T →
    ‖∑ n ∈ N,(∑ d ∈ E,a d*Y n d)*T n‖ ≤ R

/-- The kernel is a probability law on messages for each divisor. -/
def channel (E : Finset ℕ) (K : ℕ → ℕ → ℝ) :=
  ∀ d ∈ E, (∀ j,0≤K d j) ∧ HasSum (K d) 1

/-- Signed mass after disclosure. The same kernel is used on every product. -/
def report (E : Finset ℕ) (Y : ℕ → ℕ → ℂ) (K : ℕ → ℕ → ℝ)
    (a : ℕ → ℂ) (n j : ℕ) := ∑ d ∈ E,a d*Y n d*(K d j:ℂ)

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

/-- Entropy bound for a countable conditional law. Nonnegative contributions
are tested on every finite truncation, so infinity cannot be mistaken for zero. -/
def entropyBound (N E : Finset ℕ) (w K : ℕ → ℕ → ℝ) (H : ℝ) :=
  ∀ J : Finset ℕ, ∑ n ∈ N, ∑ j ∈ J,
    joint E w K n j*log ((∑ d ∈ E,w n d)/joint E w K n j) ≤ H

/-- Probability vector on a finite fibre. -/
def posterior (F : Finset ℕ) (p : ℕ → ℝ) :=
  (∀ i ∈ F,0≤p i) ∧ ∑ i ∈ F,p i=1

/-- Divergence from the uniform conditional distribution. -/
def information (F : Finset ℕ) (p : ℕ → ℝ) :=
  ∑ i ∈ F,p i*log (p i*F.card)

/-- Success under a uniformly randomized cofactor. -/
def listRate (F : Finset ℕ) (s : ℕ) :=
  (min s F.card:ℕ)/(F.card:ℝ)

/-- Each index codes a possible pair of observations (product, message).
The three sums are the prior success rate, actual success and information.
The bound even holds without requiring that posteriors average to a
uniform distribution, with information then measured from uniformity. -/
def listExperiment (B A : ℕ → Finset ℕ) (q : ℕ → ℝ) (r : ℕ → ℕ → ℝ)
    (s : ℕ) (δ P I : ℝ) :=
  (∀ k,0≤q k ∧ posterior (B k) (r k) ∧ A k ⊆ B k ∧ (A k).card≤s) ∧
  HasSum q 1 ∧ HasSum (fun k => q k*listRate (B k) s) δ ∧
  HasSum (fun k => q k*(∑ i ∈ A k,r k i)) P ∧
  HasSum (fun k => q k*information (B k) (r k)) I

/-- A matrix of constant absolute value w(n) on each fibre B(n).
For the product experiment, B(n) consists of admissible divisors,
E contains all divisors in the layer, and w(n) is 1/(nHW). -/
def uniformFibres (N E : Finset ℕ) (Y : ℕ → ℕ → ℂ)
    (B : ℕ → Finset ℕ) (w : ℕ → ℝ) :=
  ∀ n ∈ N, B n ⊆ E ∧ 0≤w n ∧
    ∀ d ∈ B n, ‖Y n d‖=w n

/-- Complex inner product with real weights on a finite interval. -/
def pairing (N : Finset ℕ) (b : ℕ → ℝ) (x y : ℕ → ℂ) :=
  ∑ n ∈ N,(b n:ℂ)*x n*conj (y n)

/-- A pair (u,v) contributes along its entire half-open log interval. -/
def places (p : ℕ × ℕ) :=
  Set.Ico (log p.1-log (1+1)) (log p.1)

/-- Allocation count in cell (w,j) at log size x. For positive pairs,
w=uv and j=Ω(u), so the sum is exactly the number of active divisors. -/
def allocation (T : Set (ℕ × ℕ)) (g : ℕ × ℕ) (x : ℝ) :=
  ∑' p : ℕ × ℕ, if (p.1*p.2,order p.1)=g ∧ p ∈ T then
    (places p).indicator (fun _ => (1:ℝ≥0∞)) x else 0

/-- Strict monotonicity including the endpoint at zero. -/
theorem Results.J_strict : StrictMonoOn J (Set.Ici 0) := by sorry

/-- An exact characterization of the root, avoiding a decimal cutoff. -/
theorem Results.root_unique :
    ∃! s : ℝ, 0≤s ∧ J s=1 := by sorry

/-- The half layer lies strictly below the threshold. -/
theorem Results.half_subcritical : J (1/2)<1 := by sorry

/-- Every parameter of the old one-sided method fails at the half
layer, with a common positive gap. -/
theorem Results.half_one_sided (ht : 1<t) : 51/50 ≤ 1/2*log (1+t)+1/t := by sorry

/-- Both generating functions have the same limiting exponential rate. -/
theorem Results.common_rate (hr : 0 < r) :
    directRate r 0 = J r ∧ reverseRate r 0 = J r := by sorry

/-- A fixed margin works for every pair of shells once the ratio is subcritical. -/
theorem Results.choose_margin (hr : 0<r) (hr' : r<1) (hj : J r<1) :
    ∃ η c, margin r η c := by sorry

/-- Integral generating function for distinct subsets of a labelled supply. -/
theorem Results.generating (S : Finset Occurrence) (t : ℝ) :
    ∑ T ∈ S.powerset, t ^ T.card = (1+t)^S.card := by sorry

/-- A pointwise lower bound on the weight of each labelled split gives a
count bound even for nonsquarefree integers. -/
theorem Results.count_selections (F : Finset (ℕ × ℕ)) (hd : 0 < d) (hm : 0 < m)
    (hx : ∀ v ∈ F, v.1 ∣ d ∧ smooth v.1 z)
    (hy : ∀ v ∈ F, v.2 ∣ m ∧ smooth v.2 z)
    (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hw : ∀ v ∈ F, X ≤ r^order v.1*t^order v.2) :
    F.card*X ≤ (1+r)^level d z*(1+t)^level m z := by sorry

/-- Split count at the exchanged scale. -/
theorem Results.direct_count (F : Finset (ℕ × ℕ)) (hd : 0 < d) (hm : 0 < m)
    (hx : ∀ v ∈ F, v.1 ∣ d ∧ smooth v.1 z)
    (hy : ∀ v ∈ F, v.2 ∣ m ∧ smooth v.2 z)
    (hc : margin r η c) (hd' : level d z ≤ (r+η)*j) (hm' : level m z ≤ (1+η)*j)
    (ho : ∀ v ∈ F, order v.2 ≤ order v.1+1) :
    F.card ≤ exp (log r⁻¹+j-c*j) := by sorry

/-- Residual split count at separated scales. -/
theorem Results.reverse_count (F : Finset (ℕ × ℕ)) (hd : 0 < d) (hm : 0 < m)
    (hx : ∀ v ∈ F, v.1 ∣ d ∧ smooth v.1 z)
    (hy : ∀ v ∈ F, v.2 ∣ m ∧ smooth v.2 z)
    (hc : margin r η c) (hs : s ≤ j)
    (hd' : level d z ≤ (r+η)*s) (hm' : level m z ≤ (1+η)*s)
    (ho : ∀ v ∈ F, order v.1+excess r η*j ≤ (order v.2:ℝ)+1) :
    F.card ≤ exp (log r⁻¹+s-c*j) := by sorry

/-- Chebyshev's estimate in exactly the multiplicative interval needed on
all three edges. The lower endpoint can be arbitrarily small. -/
theorem Results.window (S : Finset ℕ) (hX : 0 < X)
    (hs : ∀ p ∈ S, p.Prime ∧ X ≤ p ∧ (p:ℝ) ≤ 4*X) :
    ∑ p ∈ S, weight p ≤ charge := by sorry

/-- Distinct prime choices weighted by their logarithms suffice, including
when the largest prime is much smaller than the number itself. -/
theorem Results.log_supply (hn : 0 < n) (hh : capped n h) :
    log n ≤ h * ∑ p ∈ n.primeFactors, log p := by sorry

/-- Prime triples for a prefix-dependent family of intervals. -/
theorem Results.triple_bound (S : Finset Triple) (h : branching S) :
    ∑ v ∈ S, tripleWeight v ≤ charge^3 := by sorry

/-- The three-prime estimate in any root orientation. -/
theorem Results.tree_bound {q : Quad} {o : Fin 4} (S : Finset Triple)
    (hp : ∀ τ ∈ S, ∀ j, (readPrime τ j).Prime)
    (hl : ∀ τ ∈ S, legal D A (restore o q τ)) :
    ∑ τ ∈ S, tripleWeight τ ≤ charge^3 := by sorry

/-- The harmonic cost after deleting three prime factors. -/
theorem Results.peel_bound {S : Finset Quad} {o : Fin 4} (hl : ∀ q ∈ S, legal D A q)
    (hc : ∀ q ∈ S, ∀ i, capped (q i) h)
    (hs : ∀ q ∈ S, X ≤ logSizes o q) :
    X*(∑ q ∈ S, mass q) ≤ (h:ℝ)^3*((∑ q ∈ reduced o S, mass q)*charge^3) := by sorry

/-- Lower bound for the product of selected logarithms. -/
theorem Results.volume {q : Quad} (hl : legal D A q) (hd : 1<D) (ha : 1<A) (hx : 2 < q 1)
    (he : 1 < scale (q 1)) (hw : 2 < residual q) :
    log D*log A/20*exp (account q) ≤ logSizes (root q) q := by sorry

/-- The unexchanged cofactor is nontrivial if both residuals are small.
Roughness then keeps the accounting scale above h. -/
theorem Results.account_ge {q : Quad} (hc : margin r η c) (hh : 4 ≤ h) (hh' : 4 ≤ η*h)
    (hd : 1<D) (ha : 1<A) (hq : exchange D A r η h k q) :
    h ≤ account q ∧ 2 < residual q := by sorry

/-- The profile of all retained exchanges yields the correct side of
the generating-function bound at the scale determined by the four factors. -/
theorem Results.scale_profile {q : Quad} (hc : margin r η c) (hh : 4 ≤ h) (hh' : 4 ≤ η*h)
    (hd : 1<D) (ha : 1<A) (hq : exchange D A r η h k q) :
    profile r η (scale (q 1)) (account q) (ceilingAt (account q)) q := by sorry

/-- Complete finite exchange theorem. This bound counts all regular
quadruples, without coprimality or a comparison between D and A. -/
theorem Results.all_exchanges {S : Finset Quad} (hc : margin r η c) (hh : 4 ≤ h) (hh' : 4 ≤ η*h)
    (hd : 1<D) (ha : 1<A)
    (he : ∀ q ∈ S, exchange D A r η h k q) :
    (∑ q ∈ S, mass q) ≤ cost r c h*baseMass D A h k := by sorry

/-- A genuine collision gives a reduced exchange with coprime central
factors. Neither central factor is allowed to be one. -/
theorem Results.exchange_factors (hd : 1<D) (hx : d ∈ layer D k)
    (hm' : 0<m) (hr : rival D k d m) :
    ∃ u x y v : ℕ, 0<u ∧ 1<x ∧ 1<y ∧ 0<v ∧ u*x=d ∧ y*v=m ∧
      x < 2*y ∧ y < 2*x ∧ order x=order y ∧ x.Coprime y := by sorry

/-- A dyadic upper bound on the actual collision mass after deletion
of irregular pairs. There is no size constraint relating D to A. -/
theorem Results.collisions {T : Finset (ℕ × ℕ)} (hc : margin r η c) (hh : 4 ≤ h) (hh' : 4 ≤ η*h)
    (hd : 1<D) (ha : 1<A)
    (ht : ∀ b ∈ T, b.1 ∈ layer D k ∧ (A<b.2 ∧ (b.2:ℝ)≤2*A) ∧
      regular D A r η h b.1 b.2 ∧ rival D k b.1 b.2) :
    weightPairs T ≤ cost r c h*baseMass D A h k := by sorry

/-- The cubic price for prime powers is absorbed uniformly in the
two dyadic parameters. -/
theorem Results.cost_tends_to_zero (hc : 0<c) (r : ℝ) :
    Tendsto (cost r c) atTop (𝓝 0) := by sorry

/-- An elementary lower Mertens bound from the geometric product. -/
theorem Results.mertens_lower (hx : 1<X) : log (log X) ≤ primeSum X+9 := by sorry

/-- Explicit upper bound with leading constant one. -/
theorem Results.mertens_upper (hx₀ : 1<X) (hx : 1 ≤ log X) : primeSum X ≤ log (log X)+11 := by sorry

/-- Uniform lower estimate in all subcritical layers. Only the weak
prime number theorem for an ordinary dyad is used. -/
theorem Results.layer_lower : ∀ᶠ D : ℝ in atTop, ∀ k : ℕ, k ≤ supply D →
    coefficient (supply D) k ≤ 16*log D*harmonicMass (layer D (k+1)) := by sorry

/-- Normalization of the first marginal from the new collision estimate.
The constant works for every sufficiently large dyad and all the
subcritical order layers simultaneously. -/
theorem Results.left_mass : ∀ᶠ D : ℝ in atTop, ∀ k : ℕ, k ≤ supply D →
    harmonicMass (leftBank D (k+1)) ≤
      32*exp 46*log D*harmonicMass (layer D (k+1)) := by sorry

/-- Upper bound for the rough marginal, uniform in every sufficiently
large cofactor dyad. -/
theorem Results.right_mass (ha : ready A h) :
    harmonicMass (rightBank A h) ≤ exp 30*log A*rho h := by sorry

/-- Distribution of upper-profile exceptions on the conditioned divisor
layer. No joint distribution theorem for the primes is needed. -/
theorem Results.d_profile {F : Finset ℕ} (ht : 0<η) (ht' : η<1) (hr : 0≤r) (hr' : r+η/2≤1)
    (hd : 1<D) (hx : 1≤log D) (hs : 0<supply D)
    (hk : k ≤ (r+η/2)*supply D)
    (hl : coefficient (supply D) k ≤ 16*log D*harmonicMass (layer D (k+1)))
    (hF : ∀ n ∈ F,n ∈ layer D (k+1))
    (hw : ∀ n ∈ F,(r+η)*j ≤ level n (ceilingAt j)) :
    harmonicMass F ≤ front*exp (-(perturb η)^2*j)*harmonicMass (layer D (k+1)) := by sorry

/-- Scale-by-scale exponential bound already on a single dyad,
including the density of the rough conditioning event. -/
theorem Results.m_profile {F : Finset ℕ} (ht : 0<η) (ht' : η<1) (ha : ready A h)
    (hF : ∀ n ∈ F,inside A n ∧ rough n h)
    (hw : ∀ n ∈ F,(1+η)*j ≤ level n (ceilingAt j)) :
    harmonicMass F ≤ front*exp (-(perturb η)^2*j)*rho h := by sorry

/-- Lower tail of the total order. This estimate may be applied at
fixed h first. Its right-hand side is independent of h. -/
theorem Results.lower_order {F : Finset ℕ} (ht : 0<η) (ht' : η<1) (ha : ready A h)
    (hF : ∀ n ∈ F,inside A n ∧ rough n h)
    (hw : ∀ n ∈ F,(order n:ℝ) ≤ (1-η)*log (log A)) :
    harmonicMass F ≤ front*exp (-(perturb η)^2*log (log A)) := by sorry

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
        C*exp (-c*h)*hcount (allowed P) ⌊l i⌋₊ ⌊v i⌋₊ := by sorry

/-- All rival pairs in the experiment restricted to the rough dyad.
The final term, unlike the first, tends to zero with A for fixed h. -/
theorem Results.dyadic_collisions {T : Finset (ℕ × ℕ)} (hc : margin r η c) (hd : fit D r η k) (ha : ready A h)
    (hh : 4≤h) (ht : 4≤η*h) (hx : 2*x+2 ≤ h)
    (hs : ∀ b ∈ T, b.1 ∈ layer D (k+1) ∧ b.2 ∈ sieved A h ∧ rival D (k+1) b.1 b.2) :
    weightPairs T ≤ harmonicMass (layer D (k+1))*
      (totalLoss r η c h x*rho h+front*exp (-(perturb η)^2*log (log A))) := by sorry

/-- For each desired relative error and sufficiently large sieve cutoff,
all sufficiently large dyad pairs work. The bases are independent.
The assertion is uniform even for bounded positive layer orders. -/
theorem Results.uniform_collisions (hc : margin r η c) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ x : ℕ in atTop, ∃ R : ℝ, ∀ D A : ℝ, R≤D → R≤A → ∀ k : ℕ,
      (k:ℝ)+1 ≤ (r+η/4)*log (log D) →
      0<harmonicMass (layer D (k+1)) ∧
      ∀ T : Finset (ℕ × ℕ), (∀ b ∈ T,b.1 ∈ layer D (k+1) ∧
        b.2 ∈ sieved A (2*x+4) ∧ rival D (k+1) b.1 b.2) →
        weightPairs T ≤ ε*rho (2*x+4)*harmonicMass (layer D (k+1)) := by sorry

/-- Sharp comparison with the worst local shift. -/
theorem Results.survival_bounds {P : Finset ℕ} (hp : p.Prime) :
    0 ≤ artin p ∧ artin p ≤ survival P b p ∧ survival P b p ≤ 1 := by sorry

/-- The finite conditional products decrease to their infimum. -/
theorem Results.joint_limit (P : Finset ℕ) (b : ℕ) :
    Tendsto (jointFactor P b) atTop (𝓝 (conditional P b)) := by sorry

/-- The limiting product is at least one third. -/
theorem Results.conditional_lower (P : Finset ℕ) (b : ℕ) : 1/3 ≤ conditional P b := by sorry

/-- Natural density of the joint restriction, with no loss from
large squares. The finite discarded count is at most (N+b)/z. -/
theorem Results.natural_shift {P : Finset ℕ} (hp : ∀ p ∈ P,Nat.Prime p) (hb : 0<b) :
    Tendsto (frequency (admitted P b)) atTop (𝓝 (sieveMass P*conditional P b)) := by sorry

/-- Transfer valid even if the logarithmic width grows arbitrarily slowly. -/
theorem Results.window_transfer {l v : ℕ → ℝ} {Q : ℕ → Prop} {δ : ℝ} (hw : widening l v) (ht : Tendsto (frequency Q) atTop (𝓝 δ)) :
    Tendsto (fun n => hcount Q ⌊l n⌋₊ ⌊v n⌋₊/harmonicMass (band (l n) (v n)))
      atTop (𝓝 δ) := by sorry

/-- Lemma 7.1. The product is at least a third, uniformly in P and b. -/
theorem Results.squarefree_windows {P : Finset ℕ} {l v : ℕ → ℝ} (hp : ∀ p ∈ P,Nat.Prime p) (hb : 0<b) (hw : widening l v) :
    1/3 ≤ conditional P b ∧
    Tendsto (fun n => hcount (admitted P b) ⌊l n⌋₊ ⌊v n⌋₊ /
      hcount (allowed P) ⌊l n⌋₊ ⌊v n⌋₊) atTop (𝓝 (conditional P b)) := by sorry

/-- Joint recovery on a single pair of unrelated dyads. It suffices
that the order be below a bound strictly above the supplied ratio r. -/
theorem Results.dyadic_recovery (hc : margin r η c) (hb : 0<b) :
    ∃ δ R : ℝ, 0<δ ∧ 1<R ∧ ∀ D A : ℝ, R≤D → R≤A → ∀ k : ℕ,
      (k:ℝ)+1 ≤ (r+η/4)*log (log D) →
      0<harmonicMass (layer D (k+1)) ∧
      δ*harmonicMass (layer D (k+1))*harmonicMass (band A (2*A)) ≤
        weightPairs (successful D (k+1) b (band A (2*A))) := by sorry

/-- Recovery and squarefreeness hold simultaneously with positive
probability on every widening harmonic window, uniformly below any
strictly subcritical upper ratio. No lower bound on the ratio is required. -/
theorem Results.all_windows (hr : 0<r) (hr' : r<1) (hj : J r<1) (hb : 0<b) :
    ∃ ε δ R : ℝ, 0<ε ∧ 0<δ ∧ 1<R ∧
    ∀ D U V : ℝ, R≤D → 1≤U → U≤V → R≤log (V/U) →
    ∀ k : ℕ, 0<k → k ≤ (r+ε)*log (log D) →
      0<harmonicMass (layer D k)*harmonicMass (band U V) ∧
      δ*(harmonicMass (layer D k)*harmonicMass (band U V)) ≤
        weightPairs (successful D k b (band U V)) := by sorry

/-- Lemma 6.1 with one absolute constant for the larger range
0 ≤ t ≤ 3/2. The upper endpoint may be included. -/
theorem Results.weighted_count {F : Finset ℕ} (hx : 3≤X) (ht : 0≤t) (ht' : t≤3/2)
    (hF : ∀ n ∈ F, X/2<n ∧ (n:ℝ) ≤ 2*X) :
    (∑ n ∈ F, t^order n/(n:ℝ)) ≤ 2*front*(log X)^(t-1) := by sorry

/-- Every prescribed divisor costs at most three times its reciprocal,
uniformly in all windows of harmonic mass at least one. -/
theorem Results.divides_band {F : Finset ℕ} (hp : 0<p) (hu : 1≤U) (hv : U≤V)
    (hw : 1≤harmonicMass (band U V))
    (ht : ∀ n ∈ F,n ∈ band U V ∧ p∣n) :
    harmonicMass F ≤ 1/(p:ℝ)*(3*harmonicMass (band U V)) := by sorry

/-- The cost of comparable replacements of equal total order. -/
theorem Results.replacements {F : Finset ℕ} (hx : 2<x) (he : scale x=j)
    (hF : ∀ y ∈ F,x<2*y ∧ y<2*x ∧ order y=order x) :
    harmonicMass F ≤ 2*front*exp (-(j:ℝ)/2)*2^order x := by sorry

/-- One-sided estimate at a prescribed scale. -/
theorem Results.sparse_shell {F : Finset ℕ} (hd : 0<d) (hl : (level d (ceilingAt j):ℝ) ≤ 3/8*j)
    (hu : 1≤U) (hv : U≤V) (hw : 1≤harmonicMass (band U V))
    (ht : ∀ m ∈ F,m ∈ band U V ∧ ∃ x, (2<x ∧ x∣d ∧ scale x=j) ∧
      ∃ y, y∣m ∧ x<2*y ∧ y<2*x ∧ order y=order x) :
    harmonicMass F ≤ 6*front*exp (-(j:ℝ)/20)*harmonicMass (band U V) := by sorry

/-- One-sided estimate over all scales. -/
theorem Results.conditioned_sparse {F : Finset ℕ} (hc : margin (1/16) η c)
    (hd : 1<D) (hy : d ∈ layer D k) (hr : rough d h) (he : usual (1/16) η h d)
    (hu : 1≤U) (hv : U≤V) (hw : 1≤harmonicMass (band U V))
    (ht : ∀ m ∈ F, m ∈ band U V ∧ rival D k d m) :
    harmonicMass F ≤ residualLoss h*harmonicMass (band U V) := by sorry

/-- Sparse endpoint in Theorem 1.2, for all widening windows.
The collision probability tends to zero without a sieve condition. -/
theorem Results.sparse_recovery {d₀ l v : ℕ → ℝ} {K : ℕ → ℕ} (he : experiment d₀ l v K 0) :
    (∀ᶠ i in atTop, 0<normalizer (d₀ i) (l i) (v i) (K i)) ∧
    Tendsto (fun i => risk (d₀ i) (l i) (v i) (K i)) atTop (𝓝 0) := by sorry

/-- Sequential version of the simultaneous recovery and squarefree
statement. The endpoint r=0 is included. -/
theorem Results.positive_recovery {d₀ l v : ℕ → ℝ} {K : ℕ → ℕ} (he : experiment d₀ l v K r)
    (hr : 0≤r) (hr' : r<1) (hj : J r<1) (hb : 0<b) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ i in atTop,
      0<normalizer (d₀ i) (l i) (v i) (K i) ∧
      δ*normalizer (d₀ i) (l i) (v i) (K i) ≤
        weightPairs (successful (d₀ i) (K i) b (band (l i) (v i))) := by sorry

/-- The half layer on every widening window. This includes the example
with lower endpoint D and width log log D in Section 7. -/
theorem Results.half_layer {d₀ l v : ℕ → ℝ} {K : ℕ → ℕ}
    (he : experiment d₀ l v K (1/2)) (hb : 0<b) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ i in atTop,
      0<normalizer (d₀ i) (l i) (v i) (K i) ∧
      δ*normalizer (d₀ i) (l i) (v i) (K i) ≤
        weightPairs (successful (d₀ i) (K i) b (band (l i) (v i))) := by sorry

/-- Unconditional squarefree density from the real Euler product. -/
theorem Results.basel_conditional (b : ℕ) : conditional ∅ b = 6/π^2 := by sorry

/-- On a sampled factorization the absence of a rival is exactly uniqueness. -/
theorem Results.uniqueness (hd : d ∈ layer D k) :
    (∃! x, x ∈ layer D k ∧ x∣d*m) ↔ ¬rival D k d m := by sorry

/-- The explicit detector is an admissible product test. -/
theorem Results.decoder_bounded {Z : ℕ → ℂ} {Q : ℕ → Prop} (hz : supportedLabel Z Q) : boundedTest (decoder D k Z) := by sorry

/-- Exact contribution of the explicit detector, with zero contribution
from every product outside the unique, supported part. -/
theorem Results.decoder_value {Z : ℕ → ℂ} {Q : ℕ → Prop} {G : Finset ℕ} (hz : supportedLabel Z Q) :
    moment D k G Z (decoder D k Z) = (weightPairs (recognized D k G Q) : ℂ) := by sorry

/-- Even with complex product tests the defect from perfect knowledge is at most the collision probability. -/
theorem Results.support_defect {Z : ℕ → ℂ} {Q : ℕ → Prop} (hz : supportedLabel Z Q) (hp : 0<normalizer D U V k) :
    hcount Q ⌊U⌋₊ ⌊V⌋₊/harmonicMass (band U V)-risk D U V k ≤ optimum D U V k Z := by sorry

/-- A common positive correlation bound for both shifted signs.
The layer ratio may be zero, and no cofactor-window regime is imposed. -/
theorem Results.positive_signs {d₀ l v : ℕ → ℝ} {K : ℕ → ℕ} (he : experiment d₀ l v K r)
    (hr : 0≤r) (hr' : r<1) (hj : J r<1) (hb : 0<b) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ i in atTop,
      δ ≤ optimum (d₀ i) (l i) (v i) (K i) (lambdaLabel b) ∧
      δ ≤ optimum (d₀ i) (l i) (v i) (K i) (muLabel b) := by sorry

/-- Exact optimal sparse limits of Theorem 1.2(3), including optimization
over all complex product tests of modulus at most one. -/
theorem Results.sparse_signs {d₀ l v : ℕ → ℝ} {K : ℕ → ℕ} (he : experiment d₀ l v K 0) (hb : 0<b) :
    Tendsto (fun i => optimum (d₀ i) (l i) (v i) (K i) (lambdaLabel b)) atTop (𝓝 1) ∧
    Tendsto (fun i => optimum (d₀ i) (l i) (v i) (K i) (muLabel b)) atTop (𝓝 (6/π^2)) := by sorry

/-- Deterministic simultaneous form of the fourth-moment inequality. -/
theorem Results.choose_phases (N J : Finset ℕ) (u : ℕ → ℕ → ℂ) :
    ∃ z : ℕ → ℂ, (∀ j,‖z j‖=1) ∧
    ∑ n ∈ N, √(∑ j ∈ J, ‖u n j‖^2) ≤
      √2 * ∑ n ∈ N, ‖∑ j ∈ J,z j*u n j‖ := by sorry

/-- The matrix norm bounds the average row Euclidean norm. -/
theorem Results.row_energy {N E : Finset ℕ} {Y : ℕ → ℕ → ℂ} {R : ℝ} (hc : cutBound N E Y R) :
    ∑ n ∈ N, √(∑ d ∈ E, ‖Y n d‖^2) ≤ √2*R := by sorry

/-- The reciprocal square root moment from Corollary 4.2. -/
theorem Results.inverse_moment {N E : Finset ℕ} {Y : ℕ → ℕ → ℂ} {R : ℝ} {B : ℕ → Finset ℕ} {w : ℕ → ℝ} (hc : cutBound N E Y R) (hu : uniformFibres N E Y B w) :
    ∑ n ∈ N,w n*√(B n).card ≤ √2*R := by sorry

/-- Both the small-fibre probability and the optimal success of a list
before side information tend to zero with the unassisted norm. -/
theorem Results.multiplicity {N E : Finset ℕ} {Y : ℕ → ℕ → ℂ} {R : ℝ} {B : ℕ → Finset ℕ} {w : ℕ → ℝ} (hc : cutBound N E Y R) (hu : uniformFibres N E Y B w) (s : ℕ) :
    (∑ n ∈ N with (B n).card≤s,w n*(B n).card) ≤
      (∑ n ∈ N,w n*(min s (B n).card:ℕ)) ∧
    (∑ n ∈ N,w n*(min s (B n).card:ℕ)) ≤ √(2*s)*R := by sorry

/-- All exponential tilts, before specializing the list inequality. -/
theorem Results.list_variational {B A : ℕ → Finset ℕ} {q : ℕ → ℝ} {r : ℕ → ℕ → ℝ} {s : ℕ} {δ P I : ℝ} {α : ℝ} (he : listExperiment B A q r s δ P I)
    (ha : 1≤α) (hd : 0<δ) :
    P*log α ≤ I+log (1+(α-1)*δ) := by sorry

/-- Corollary 4.2 with a smaller remainder than log 2. -/
theorem Results.list_information {B A : ℕ → Finset ℕ} {q : ℕ → ℝ} {r : ℕ → ℕ → ℝ} {s : ℕ} {δ P I : ℝ} (he : listExperiment B A q r s δ P I)
    (hd : 0<δ) (hd' : δ≤1) :
    P*log (1/δ) ≤ I+log (2-δ) ∧ P*log (1/δ) ≤ I+log 2 := by sorry

/-- Countable observations, every positive-mass list guaranteed correct. -/
theorem Results.guaranteed_information {B A : ℕ → Finset ℕ} {q : ℕ → ℝ} {r : ℕ → ℕ → ℝ} {s : ℕ} {δ P I : ℝ} (he : listExperiment B A q r s δ P I)
    (hh : ∀ k,0<q k → (∑ i ∈ A k,r k i)=1) {C : ℝ}
    (hc : HasSum (fun k => q k*log (((B k).card:ℝ)/(min s (B k).card:ℕ))) C) :
    C≤I := by sorry

/-- A channel with only M equiprobable reports on a fibre of size M
attains the exact information lower bound for certain recovery. -/
theorem Results.optimal_lists {F : Finset ℕ} (hf : F.Nonempty) (hs : 0<s) :
    ∃ (A : ℕ → Finset ℕ) (r : ℕ → ℕ → ℝ),
      (∀ z ∈ F,A z ⊆ F ∧ (A z).card≤s ∧ posterior F (r z) ∧
        (∑ i ∈ A z,r z i)=1 ∧
        information F (r z)=log ((F.card:ℝ)/(min s F.card:ℕ))) ∧
      ∀ i ∈ F, (∑ z ∈ F, r z i)/(F.card:ℝ)=1/F.card := by sorry

/-- Countable alphabets and arbitrary complex tests of the observed pair. -/
theorem Results.disclosure {N E : Finset ℕ} {Y : ℕ → ℕ → ℂ} {w K : ℕ → ℕ → ℝ} {a : ℕ → ℂ} {T : ℕ → ℕ → ℂ} (hw : dominated N E Y w) (hk : channel E K)
    (ha : boundedTest a) (ht : ∀ n ∈ N,boundedTest (T n)) :
    ‖∑ n ∈ N, ∑' j, report E Y K a n j*T n j‖ ≤ messageValue N E Y K a := by sorry

/-- Proposition 4.3. The retained sets may vary with the row and need
not consist of the most likely symbols. -/
theorem Results.top_messages {N E : Finset ℕ} {Y : ℕ → ℕ → ℂ} {R : ℝ} {w K : ℕ → ℕ → ℝ} {a : ℕ → ℂ} {F₀ : ℕ → Finset ℕ} {L : ℕ} (hc : cutBound N E Y R) (hw : dominated N E Y w)
    (hk : channel E K) (ha : boundedTest a) (hf : ∀ n ∈ N,(F₀ n).card≤L) :
    messageValue N E Y K a ≤ √(2*L)*R+
      ∑ n ∈ N, ((∑ d ∈ E,w n d)-∑ j ∈ F₀ n,joint E w K n j) := by sorry

/-- A variational cost for prediction. No fixed list length and no
tail estimate on the message alphabet are needed. -/
theorem Results.message_entropy {N E : Finset ℕ} {Y : ℕ → ℕ → ℂ} {R : ℝ} {w K : ℕ → ℕ → ℝ} {a : ℕ → ℂ} {H : ℝ} (hc : cutBound N E Y R) (hw : dominated N E Y w)
    (hk : channel E K) (ha : boundedTest a) (hh : entropyBound N E w K H) (ht : 0<t) :
    2*(1+log t)*messageValue N E Y K a ≤ H+2*t*(√2*R) := by sorry

/-- Optimized bound. To retain a fixed nonzero predictive value,
conditional entropy must grow at least logarithmically in inverse norm. -/
theorem Results.message_cost {N E : Finset ℕ} {Y : ℕ → ℕ → ℂ} {R : ℝ} {w K : ℕ → ℕ → ℝ} {a : ℕ → ℂ} {H : ℝ} (hc : cutBound N E Y R) (hw : dominated N E Y w)
    (hk : channel E K) (ha : boundedTest a) (hh : entropyBound N E w K H) (hr : 0<R) :
    2*messageValue N E Y K a*log (messageValue N E Y K a/(√2*R)) ≤ H := by sorry

/-- Entropy may increase along the sequence. In applications G is
any diverging lower bound for the reciprocal unassisted norm. -/
theorem Results.message_decay (G H M : ℕ → ℝ) (hg : Tendsto G atTop atTop)
    (hh : Tendsto (fun i => H i/log (G i)) atTop (𝓝 0))
    (hm : ∀ᶠ i in atTop,0≤M i ∧ 2*(1+log (G i))*M i ≤ H i+2*G i*(√2*(1/G i))) :
    Tendsto M atTop (𝓝 0) := by sorry

/-- In the matrix setting the coefficient two in front of log(1/R)
cannot be increased. This example makes no assertion of arithmetic
sharpness for the restricted family of divisor matrices. -/
theorem Results.sharp_message (hm : 0<m) :
    ∃ (Y : ℕ → ℕ → ℂ) (w K : ℕ → ℕ → ℝ),
    cutBound (range m) (range m) Y (1/√m) ∧ dominated (range m) (range m) Y w ∧
    channel (range m) K ∧ (∑ n ∈ range m,∑ d ∈ range m,w n d)=1 ∧
    entropyBound (range m) (range m) w K (log m) ∧
    messageValue (range m) (range m) Y K (fun _ => 1) = 1 := by sorry

/-- Uniform Gram bound on the active allocations, including the
common bounded multiplier and coefficients of Proposition 3.1. -/
theorem Results.allocation_transfer {N J : Finset ℕ} {b : ℕ → ℝ} {u : ℕ → ℕ → ℂ} {ε : ℝ} {x y : ℕ → ℂ} (hb : ∀ n ∈ N,0≤b n) (hx : ∀ i ∈ J,boundedTest (u i))
    (he : ∀ i ∈ J,∀ j ∈ J,i≠j → ‖pairing N b (u i) (u j)‖≤ε)
    (hε : 0≤ε) (hc : boundedTest x) (ht : boundedTest y) :
    ‖∑ n ∈ N,(b n:ℂ)*y n*(∑ i ∈ J,x i*u i n)‖^2 ≤
      (∑ n ∈ N,b n)*((J.card:ℝ)*((∑ n ∈ N,b n)+J.card*ε)) := by sorry

/-- Proposition 3.1, the complete first moment. The weights may be
arbitrary nonnegative functions of (product, order). Tonelli permits
an arbitrary countable set of allocations with no truncation. -/
theorem Results.allocation_moment (T : Set (ℕ × ℕ)) (W : ℕ × ℕ → ℝ≥0∞) :
    (∫⁻ x : ℝ, ∑' g,W g*allocation T g x) =
      ENNReal.ofReal (log 2) * ∑' p : ℕ × ℕ, if p ∈ T then W (p.1*p.2,order p.1) else 0 := by sorry

/-- At the critical ratio, summing over every order on the good
support costs only the geometric factor 1/(1-r). -/
theorem Results.support_price (S : Finset ℕ) {r B : ℝ} (hr : 0≤r) (hr' : r<1)
    (hb : 0≤B) (hs : ∀ j ∈ S,r^j≤B) :
    ∑ j ∈ S,r^j ≤ B/(1-r) := by sorry

/-- A centred standardized block with fourth moment at most four
has a right tail of probability at least 1/32 beyond 1/4. -/
theorem Results.block_probability (S : Finset ℕ) (p x : ℕ → ℝ)
    (hp : ∀ i ∈ S,0≤p i) (ht : ∑ i ∈ S,p i=1)
    (hm : ∑ i ∈ S,p i*x i=0) (hv : ∑ i ∈ S,p i*(x i)^2=1)
    (hk : ∑ i ∈ S,p i*(x i)^4≤4) :
    1/32 ≤ ∑ i ∈ S with 1/4<x i,p i := by sorry

/-- Fourth moments accumulate with coefficient three in the variance
squared, up to the individual fourth-moment contributions. -/
theorem Results.kurtosis (V K v w : ℕ → ℝ)
    (hv : V 0=0) (hk : K 0=0)
    (hs : ∀ i,V (i+1)=V i+v i)
    (ht : ∀ i,K (i+1)=K i+6*V i*v i+w i) (n : ℕ) :
    K n≤3*V n^2+∑ i ∈ range n,w i := by sorry

end
end ShiftedCofactor
end
