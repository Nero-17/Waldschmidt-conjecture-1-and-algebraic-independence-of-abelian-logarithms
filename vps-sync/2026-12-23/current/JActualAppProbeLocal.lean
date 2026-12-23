import JActualAppProbeEvaluate
import JActualAppProbeTransport
import Q484.Spectral.PolynomialCost

namespace Q484.Spectral
open Q484.Tensor Q484.Unnumbered20 Real Polynomial
open scoped Classical
set_option maxHeartbeats 2300000

theorem actualProbeLocal29 {J : Type} (s d L : ℕ) (U : ℝ)
    (C H : J → Type) [∀ v, Fintype (C v)] [∀ v, Fintype (H v)]
    [∀ v, DecidableEq (C v)] [∀ v, DecidableEq (H v)]
    (M : ∀ v, (Fin s → Fin 2) → ℕ → Matrix (C v × H v) (C v × H v) GaussianInt[X])
    (left : ∀ v, Matrix (EndIndex s d) (C v × H v) GaussianInt[X])
    (right : ∀ v, Matrix (C v × H v) (EndIndex s d) GaussianInt[X])
    (l m r : J → ℕ) (f : ProbeImage) (cost : J → ℕ → ℝ)
    (ρ : J → ℕ)
    (V : ∀ v, Fin s → Bool → Matrix (H v) (H v) GaussianInt[X])
    (P : ∀ v, Fin s → Bool → Matrix (C v × H v) (Fin (ρ v)) GaussianInt[X])
    (D : ∀ v, Fin s → Bool → Matrix (Fin (ρ v)) (C v × H v) GaussianInt[X])
    (model : ∀ v (j : Fin s) w, M v w j.rev.val =
      polynomialStep (V v j (decide (w j.rev = 1))) (P v j (decide (w j.rev = 1)))
        (D v j (decide (w j.rev = 1))))
    (localCost : ∀ v (j : Fin s) (W : Bool → Matrix (H v) (H v) ℂ)
      (A B : Matrix (C v × H v) (C v × H v) ℂ), A.rank ≤ ρ v → B.rank ≤ ρ v →
      f.cost (Bool × Bool) (fun i => extendedPosition s U (stepSite j i))
        (correctionTarget (C v) (H v)) (actualStep W A B) ≤ cost v j.rev.val)
    {Q : OrdinarySystem (ExtendedSites s)} {a : ℝ}
    (hn : ProbeNormal f.cost (extendedPosition s U) Q a) :
    let K := (Fin (2*L+1) × Bool) × J
    let ev := fun (k : K) n => gaussianEval (if k.1.2 then gaussianPlus else gaussianMinus)
      n (laurentNodes L k.1.1)
    let T := fun (k : K) u i => (M k.2 u i).map (ev k (m k.2))
    let R := fun (k : K) => (right k.2).map (ev k (r k.2))
    let B := fun (k : K) => (left k.2).map (ev k (l k.2))
    0 < a → ∀ (k : K) (j : Fin s), Q.value (transferInput s d (C k.2) (H k.2))
      (chainFactor (T k) (R k) (B k) (.inl j)) ≤ exp (cost k.2 j.rev.val * log 2 / a) := by
  intro K ev T R B ha k j
  refine polynomialCost (M k.2) (R k) (B k) j (V k.2 j) (P k.2 j) (D k.2 j)
    (model k.2 j) (if k.1.2 then gaussianPlus else gaussianMinus) (m k.2) 0
    (laurentNodes L k.1.1) (laurentNodes_ne_zero L k.1.1)
    (Q.value (transferInput s d (C k.2) (H k.2)))
    (Q.placed (stepSite j) (correctionTarget (C k.2) (H k.2)))
    (Q.placeExplicit _ _ _) _ ?_
  intro A B' hA hB
  exact probeStepTransport29 (f := f) hn ha j _ A B' _ (localCost k.2 j _ A B' hA hB)

#print axioms actualProbeLocal29
end Q484.Spectral
