import N50
import N51
import Q484.Perimeter.FlatLaw

namespace Q484.Spectral
open Q484.Tensor Q484.OneEquation Q484.Unnumbered20 Q484.Perimeter Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- The terminal flux and the ordinary complex plane for the main argument.
The target family is fixed before any choice of terminals. -/
theorem n1BoundaryInputs (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25) :
    (∀ T ∈ ordinaryTargets, T.ordinary) ∧
    (∀ T ∈ ordinaryTargets, T.kirszbraun) ∧
    (∀ T ∈ ordinaryTargets, T.extension) ∧
    fixedTerminalFlux ordinaryTargets ∧
    ∃ raw : ProbeGlobalCost, (probeEuclideanTarget raw).ordinary ∧
      ∀ (S : Type) [Fintype S] [Nonempty S] (p : S → ℝ × ℝ), Function.Injective p →
        raw S p (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
          (fullDiagonal Set.univ (ZMod 2)) = Q484.Tensor.δ (Set.range p) := by
  obtain ⟨ord,kir,ext,flux,⟨raw,hr⟩,_⟩ := n50_plane extension comparison boundary plane
  exact ⟨ord,kir,ext,flux,raw,hr,ordinary_flat_law raw hr⟩

theorem n1BoundaryFlux (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25) :
    fixedTerminalFlux ordinaryTargets ∧ ∃ raw : ProbeGlobalCost, (probeEuclideanTarget raw).ordinary := by
  obtain ⟨_,_,_,flux,raw,hr,_⟩ := n1BoundaryInputs extension comparison boundary plane
  exact ⟨flux,raw,hr⟩

/-- For one fixed embedding and cost, every support admits the perimeter
formula. Any enumeration of its convex boundary gives the same network bill. -/
theorem n1Boundary {𝕜 X : Type} [Field 𝕜] [CharZero 𝕜] [MetricSpace X]
    (f : ℝ × ℝ → X) (iso : ∀ a b, dist (f a) (f b) = cartesianLength a b)
    (price : Set X → ℝ)
    (cost : ∀ (S : Type) [Fintype S] (p : S → X) (D : S → Type)
      [∀ i, Fintype (D i)], ((∀ i, D i) → 𝕜) → ℝ)
    (full : ∀ (S : Type) [Fintype S] [Nonempty S] (p : S → X), Function.Injective p →
      cost S p (fun i => i ∈ (Set.univ : Set S) → Fin 2)
        (Q484.Perimeter.Scalar.fullDiagonal Set.univ (Fin 2)) = price (Set.range p))
    (insertTrivial : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      ∀ I : Set S, I.Nonempty → cost S p (fun i => i ∈ I → Fin 2)
        (Q484.Perimeter.Scalar.fullDiagonal I (Fin 2)) =
        cost I (fun i : I => p i.val) (fun i => i ∈ (Set.univ : Set I) → Fin 2)
          (Q484.Perimeter.Scalar.fullDiagonal Set.univ (Fin 2)))
    (wire : ∀ a b : X, a ≠ b →
      cost (Fin 2) ![a,b] (fun i => i ∈ (Set.univ : Set (Fin 2)) → Fin 2)
        (Q484.Perimeter.Scalar.fullDiagonal Set.univ (Fin 2)) = dist a b)
    (collapse : ∀ (S : Type) [Fintype S] [Subsingleton S] (p : S → X)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 → cost S p D V = 0)
    (systems : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      (∃ i j, 0 < dist (p i) (p j)) →
      ∃ t : ℝ, 0 < t ∧ ∃ Q : Q484.Perimeter.Scalar.OrdinarySystem 𝕜 S,
        Q.value (fun i => i ∈ (Set.univ : Set S) → Fin 2) (Q484.Perimeter.Scalar.fullDiagonal Set.univ (Fin 2)) = 2 ∧
        ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 →
          cost S p D V = t * (Real.log (Q.value D V) / Real.log 2))
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25)
    {S J U : Type} [Fintype S] [Fintype J] [Fintype U]
    (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hs : ∀ j, (support j).Nontrivial)
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G E : (∀ i, D i) → ℝ) (split : originalIndicator support A D read = Z + G + E)
    (b q : ℕ) (hq : 0 < q)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ))
    (j : S ↪ U) (x : U → ℝ × ℝ) (hj : ∀ i, x (j i) = p i)
    {L M : ℝ} (tree : TreeSpan x Set.univ L) (hM : 0 ≤ M)
    (hz : geodesicLogBound p D (fun i => (Z i : ℂ)) M) :
    let Y := originalIndicator support A D read
    let ε := frob E / frob Y
    let ρ := log (1+3*ε) / log 2 + (b : ℝ) / (b + (q : ℝ))
    ρ ≤ 2/3 →
    (∀ V : Set (ℝ × ℝ), V.Finite → V.Nonempty →
      price (f '' V) = Q484.Tensor.δ V ∧
      (f '' V).Finite ∧ (f '' V).Nonempty ∧
      price (f '' V) = (∫ θ in (0 : ℝ)..Real.pi, width (convexHull ℝ V) θ) / 2 ∧
      (∃ (p : ℕ → ℝ × ℝ) (n : ℕ), boundaryOrder51 p n ∧
        boundarySites51 p n ⊆ V ∧ convexHull ℝ (boundarySites51 p n) = convexHull ℝ V ∧
        price (f '' V) = closedSum51 cartesianLength p n / 2) ∧
      (∀ (r : ℕ → ℝ × ℝ) (m : ℕ), boundaryOrder51 r m →
        convexHull ℝ (boundarySites51 r m) = convexHull ℝ V →
        price (f '' V) = closedSum51 cartesianLength r m / 2) ∧
      (∀ a b : ℝ × ℝ, convexHull ℝ V = convexHull ℝ ({a,b} : Set (ℝ × ℝ)) →
        price (f '' V) = dist (f a) (f b)) ∧
      (∀ a : ℝ × ℝ, V = {a} → price (f '' V) = 0)) ∧
    let bound := M + ρ * (siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2)) +
      L * patternEntropy ρ
    let bill := fun w : J → ℝ => ∑ a, (log (Fintype.card (A a)) / log 2) * w a
    bill (fun a => Q484.Tensor.δ (p '' support a)) ≤ bound ∧
    bill (fun a => price (f '' (p '' support a))) ≤ bound ∧
    ∀ (u : J → ℕ → ℝ × ℝ) (m : J → ℕ), (∀ a, boundaryOrder51 (u a) (m a)) →
      (∀ a, convexHull ℝ (boundarySites51 (u a) (m a)) = convexHull ℝ (p '' support a)) →
      bill (fun a => closedSum51 cartesianLength (u a) (m a) / 2) ≤ bound := by
  intro Y ε ρ hρ
  have law := n51 f iso price cost full insertTrivial wire collapse systems
  have planar := (n51_plane f iso price cost full insertTrivial wire collapse systems).2.1
  refine ⟨fun V hv nv => ⟨(planar V hv nv).2.2,law V hv nv⟩,?_⟩
  intro bound bill
  have network : bill (fun a => Q484.Tensor.δ (p '' support a)) ≤ bound :=
    n50 extension comparison boundary p hp support A ha hs D read Z G E split b q hq
      hZ hG j x hj tree hM hz hρ
  have fin (a : J) : (p '' support a).Finite := (Set.toFinite (support a)).image p
  have ne (a : J) : (p '' support a).Nonempty := (hs a).nonempty.image p
  have priced : bill (fun a => price (f '' (p '' support a))) ≤ bound := by
    have eq : (fun a => price (f '' (p '' support a))) =
        (fun a => Q484.Tensor.δ (p '' support a)) :=
      funext fun a => (planar _ (fin a) (ne a)).2.2
    rw [eq]
    exact network
  refine ⟨network,priced,?_⟩
  intro u m order hull
  have eq : (fun a => price (f '' (p '' support a))) =
      (fun a => closedSum51 cartesianLength (u a) (m a) / 2) :=
    funext fun a => (law _ (fin a) (ne a)).2.2.2.2.1 (u a) (m a) (order a) (hull a)
  rw [← eq]
  exact priced

#print axioms n1BoundaryInputs
#print axioms n1BoundaryFlux
#print axioms n1Boundary
end
end Q484.Spectral
