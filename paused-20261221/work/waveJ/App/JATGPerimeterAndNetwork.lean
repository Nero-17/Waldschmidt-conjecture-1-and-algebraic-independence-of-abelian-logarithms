import JATGAppFan
import JATGAppAllSupports

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor
open scoped Classical
noncomputable section

/-- ATG §3.2. The data used on an injectively placed finite family.
The insertion identity is needed only for a binary diagonal. -/
theorem atgPerimeterAndNetwork {𝕜 X : Type} [Field 𝕜] [CharZero 𝕜] [MetricSpace X]
    (f : ℝ × ℝ → X) (iso : ∀ a b, dist (f a) (f b) = cartesianLength a b)
    (price : Set X → ℝ)
    (cost : ∀ (S : Type) [Fintype S] (p : S → X) (D : S → Type)
      [∀ i, Fintype (D i)], ((∀ i, D i) → 𝕜) → ℝ)
    (full : ∀ (S : Type) [Fintype S] [Nonempty S] (p : S → X), Function.Injective p →
      cost S p (fun i => i ∈ (Set.univ : Set S) → Fin 2)
        (Scalar.fullDiagonal Set.univ (Fin 2)) = price (Set.range p))
    (insertTrivial : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      ∀ I : Set S, I.Nonempty → cost S p (fun i => i ∈ I → Fin 2)
        (Scalar.fullDiagonal I (Fin 2)) =
        cost I (fun i : I => p i.val) (fun i => i ∈ (Set.univ : Set I) → Fin 2)
          (Scalar.fullDiagonal Set.univ (Fin 2)))
    (wire : ∀ a b : X, a ≠ b →
      cost (Fin 2) ![a,b] (fun i => i ∈ (Set.univ : Set (Fin 2)) → Fin 2)
        (Scalar.fullDiagonal Set.univ (Fin 2)) = dist a b)
    (collapse : ∀ (S : Type) [Fintype S] [Subsingleton S] (p : S → X)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 → cost S p D V = 0)
    (systems : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      (∃ i j, 0 < dist (p i) (p j)) →
      0 < price (Set.range p) ∧ ∃ Q : Scalar.OrdinarySystem 𝕜 S,
        ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 →
          cost S p D V = price (Set.range p) * (Real.log (Q.value D V) / Real.log 2)) :
    (∀ V : Set (ℝ × ℝ), V.Finite → V.Nonempty →
      ∃! l, FanPerimeter1513 V l ∧ price (f '' V) = l / 2) ∧
    (∀ (S : Type) [Fintype S] [DecidableEq S] (p : S → ℝ × ℝ)
    (hp : Function.Injective p) (J : Type) [Fintype J] (I : J → Set S)
    (D : J → Type) [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)],
    (∑ j, cost S (f ∘ p) (fun i => i ∈ I j → D j) (Scalar.fullDiagonal (I j) (D j))) =
      ∑ j, δ (p '' I j) * (Real.log (Fintype.card (D j)) / Real.log 2)) := by
  constructor
  · exact fanPrice1513 price f
      (atgPlaneField1500 f iso price cost full insertTrivial wire collapse systems).1
  · exact atgAllSupports1513 f iso price cost full insertTrivial wire collapse systems

#print axioms atgPerimeterAndNetwork
end
end Q484.Perimeter
