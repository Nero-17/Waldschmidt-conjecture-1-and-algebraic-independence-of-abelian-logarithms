import JActualBoundary51
import JATGOrderedPerimeter
import JATGPerimeterAndNetwork
import JATGAppAllSupports

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor
open scoped Classical
noncomputable section

/-- ATG §3.2. The data used on an injectively placed finite family.
The insertion identity is needed only for a binary diagonal. -/
theorem n51_boundary {𝕜 X : Type} [Field 𝕜] [CharZero 𝕜] [MetricSpace X]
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
    ∀ V : Set (ℝ × ℝ), V.Finite → V.Nonempty →
      ∃ (p : ℕ → ℝ × ℝ) (n : ℕ), boundaryOrder51 p n ∧
        boundarySites51 p n ⊆ V ∧ convexHull ℝ (boundarySites51 p n) = convexHull ℝ V ∧
        price (f '' V) = closedSum51 cartesianLength p n / 2 ∧
        closedSum51 cartesianLength p n =
          (∫ θ in (0 : ℝ)..Real.pi, width (convexHull ℝ V) θ) ∧
        ∀ (r : ℕ → ℝ × ℝ) (m : ℕ), boundaryOrder51 r m →
          convexHull ℝ (boundarySites51 r m) = convexHull ℝ V →
          closedSum51 cartesianLength r m = closedSum51 cartesianLength p n := by
  intro V hv hn
  obtain ⟨p,n,hp,sub,eq⟩ := existsBoundary51 V hv hn
  have h := orderedHullIntegral51 p n hp V eq
  refine ⟨p,n,hp,sub,eq,atgOrderedPerimeter f iso price cost full insertTrivial wire collapse systems V hv hn p n hp eq,h,?_⟩
  intro r m hr he
  exact (orderedHullIntegral51 r m hr V he).trans h.symm
end
end Q484.Perimeter
