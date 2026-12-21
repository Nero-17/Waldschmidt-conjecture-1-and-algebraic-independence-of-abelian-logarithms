import JATGFiniteHullPerimeter
import JATGAppAllSupports

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor
open scoped Classical
noncomputable section

/-- ATG §3.2. The data used on an injectively placed finite family.
The insertion identity is needed only for a binary diagonal. -/
theorem atgNonemptySites1547 {𝕜 X : Type} [Field 𝕜] [CharZero 𝕜] [MetricSpace X]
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
    (collapse : ∀ (S : Type) [Fintype S] [Subsingleton S] [Nonempty S] (p : S → X)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 → cost S p D V = 0)
    (systems : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      (∃ i j, 0 < dist (p i) (p j)) →
      0 < price (Set.range p) ∧ ∃ Q : Scalar.OrdinarySystem 𝕜 S,
        ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 →
          cost S p D V = price (Set.range p) * (Real.log (Q.value D V) / Real.log 2)) :
    (∀ (V : Set (ℝ × ℝ)), V.Finite → V.Nonempty →
      ∃! length : ℝ, (∃ (p : ℕ → ℝ × ℝ) (n : ℕ), boundaryOrder51 p n ∧
        boundarySites51 p n ⊆ V ∧ convexHull ℝ (boundarySites51 p n) = convexHull ℝ V ∧
        closedSum51 cartesianLength p n = length) ∧ price (f '' V) = length / 2) ∧
    (∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (p : S → ℝ × ℝ),
      Function.Injective p → ∀ (J : Type) [Fintype J] (I : J → Set S)
        (D : J → Type) [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)],
      (∑ j, cost S (f ∘ p) (fun i => i ∈ I j → D j) (Scalar.fullDiagonal (I j) (D j))) =
        ∑ j, δ (p '' I j) * (Real.log (Fintype.card (D j)) / Real.log 2)) := by
  let extended : ∀ (S : Type) [Fintype S] (p : S → X) (D : S → Type)
      [∀ i, Fintype (D i)], ((∀ i, D i) → 𝕜) → ℝ := by
    intro S inst p D fin V
    exact if Nonempty S then cost S p D V else 0
  have full' : ∀ (S : Type) [Fintype S] [Nonempty S] (p : S → X), Function.Injective p →
      extended S p (fun i => i ∈ (Set.univ : Set S) → Fin 2)
        (Scalar.fullDiagonal Set.univ (Fin 2)) = price (Set.range p) := by
    intro S inst ne p hp
    simpa only [extended, if_pos ne] using full S p hp
  have ins' : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      ∀ I : Set S, I.Nonempty → extended S p (fun i => i ∈ I → Fin 2)
        (Scalar.fullDiagonal I (Fin 2)) =
        extended I (fun i : I => p i.val) (fun i => i ∈ (Set.univ : Set I) → Fin 2)
          (Scalar.fullDiagonal Set.univ (Fin 2)) := by
    intro S inst p hp I hi
    have ne : Nonempty S := ⟨hi.choose⟩
    simpa only [extended, if_pos ne, if_pos hi.to_subtype] using insertTrivial S p hp I hi
  have wire' : ∀ a b : X, a ≠ b →
      extended (Fin 2) ![a,b] (fun i => i ∈ (Set.univ : Set (Fin 2)) → Fin 2)
        (Scalar.fullDiagonal Set.univ (Fin 2)) = dist a b := by
    intro a b hab
    simpa only [extended, if_pos (inferInstance : Nonempty (Fin 2))] using wire a b hab
  have coll' : ∀ (S : Type) [Fintype S] [Subsingleton S] (p : S → X)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 →
        extended S p D V = 0 := by
    intro S inst sub p D fin V hv
    by_cases ne : Nonempty S
    · letI := ne
      simpa only [extended, if_pos ne] using collapse S p D V hv
    · simp only [extended, if_neg ne]
  have sys' : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      (∃ i j, 0 < dist (p i) (p j)) →
      0 < price (Set.range p) ∧ ∃ Q : Scalar.OrdinarySystem 𝕜 S,
        ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 →
          extended S p D V = price (Set.range p) * (Real.log (Q.value D V) / Real.log 2) := by
    intro S inst p hp pos
    have ne : Nonempty S := ⟨pos.choose⟩
    simpa only [extended, if_pos ne] using systems S p hp pos
  refine ⟨atgFiniteHullPerimeter f iso price extended full' ins' wire' coll' sys', ?_⟩
  intro S inst dec ne p hp J fj I D fd nd
  simpa only [extended, if_pos ne] using
    atgAllSupports1513 f iso price extended full' ins' wire' coll' sys' S p hp J I D

#print axioms atgNonemptySites1547
end
end Q484.Perimeter
