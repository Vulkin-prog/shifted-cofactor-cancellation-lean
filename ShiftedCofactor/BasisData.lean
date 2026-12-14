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

The definitions are repeated in the independent statement file. This module
keeps the import order and compiler-generated proof names consistent.
-/

open Finset Filter Real
open ArithmeticFunction (liouville moebius)
open scoped Classical Topology ComplexConjugate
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

end
end ShiftedCofactor
end
