import N50_Capacity
import N50_Plane
import N51
import Q484.Spectral.SweepFlux

namespace Q484.Spectral
open Q484.Tensor Q484.Perimeter MeasureTheory
open scoped Classical
noncomputable section

variable {r R : ℕ} {J : Type} [Fintype J] (P : J → FixedPorts r R)
  (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)

/-- The multiplicity index is retained even if distinct checks have
the same physical location. No rounding is used. -/
def n50OriginalFlux (star : J → Bool × ℝ → Fin r) (d : Bool × ℝ) : ℝ :=
  ∑ _k : Fin (R^3), ∑ a, ∑ j ∈ (P a).sites.erase (star a d),
    ∑ y ∈ freeChecks R (P a).sites j,
      direction d (latticePoint x origin y) / R * Real.logb 2 (P a).m

theorem n50_flux_remainder (a : J) :
    (∫ d, direction d (inputRemainder x origin R (P a).sites) / R *
      Real.logb 2 (P a).m ∂directionMeasure) = 0 := by
  apply integral_antipodal_zero _ directionFlip_preserving
  · exact ((directionIntegrable _ (fun b => (direction_continuous b
      (inputRemainder x origin R (P a).sites)).continuousOn)).div_const _).mul_const _
  · intro d
    rw [direction_flip, neg_div, neg_mul]

theorem n50_flux_port (d : Bool × ℝ)
    (c : PortChoice P (fun j => direction d (x j))) (a : J) :
    sweepCapacity R (fun e => (P e).sites) (fun e => Real.logb 2 (P e).m) c.star =
      n50Capacity P ∧
    (∑ j ∈ (P a).sites.erase (c.star a), ∑ y ∈ freeChecks R (P a).sites j,
      direction d (latticePoint x origin y) / R * Real.logb 2 (P a).m) =
      direction d (inputRemainder x origin R (P a).sites) / R * Real.logb 2 (P a).m +
      (R : ℝ)^r / R * Real.logb 2 (P a).m *
        (P a).sites.sup' ⟨c.star a,c.mem a⟩ (fun j => direction d (x j)) := by
  refine ⟨n50_capacity_eq P c, free_flux_max x origin R _ _ (c.mem a) (direction d) ?_ _⟩
  intro j hj
  by_cases he : j = c.star a
  · subst j
    exact le_rfl
  · exact (c.largest a j hj he).le

/-- The identity holds even when ties are resolved arbitrarily, without
a measurability assumption on the rule used to resolve them. -/
theorem n50_flux (hR : 0 < R) (star : J → Bool × ℝ → Fin r)
    (hs : ∀ a d, star a d ∈ (P a).sites)
    (hm : ∀ a d, ∀ j ∈ (P a).sites, direction d (x j) ≤ direction d (x (star a d))) :
    (∫ d, n50OriginalFlux P x origin star d ∂directionMeasure) =
      ((Fintype.card (LatticeCell r R) / R : ℕ) : ℝ) *
        ∑ a, Real.logb 2 (P a).m * δ ((P a).sites.image x) := by
  have hn (a : J) : (P a).sites.Nonempty := ⟨_,hs a (true,0)⟩
  unfold n50OriginalFlux
  rw [(n50_counts r R hR).2, Nat.cast_pow,
    integrated_sweep_flux x origin R hR (fun a => (P a).sites) hn
      (fun a => Real.logb 2 (P a).m) _ directionFlip_preserving direction direction_flip
      (fun v => directionIntegrable _ (fun b => (direction_continuous b v).continuousOn))
      (fun a => directionFluxIntegrable x _ (hn a)) star hs hm]
  simp only [directionFluxIntegral]

theorem n50_flux_normalization {𝕜 X : Type} [Field 𝕜] [CharZero 𝕜] [MetricSpace X]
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
      ∃ t : ℝ, 0 < t ∧ ∃ Q : Scalar.OrdinarySystem 𝕜 S,
        Q.value (fun i => i ∈ (Set.univ : Set S) → Fin 2) (Scalar.fullDiagonal Set.univ (Fin 2)) = 2 ∧
        ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 →
          cost S p D V = t * (Real.log (Q.value D V) / Real.log 2)) :
    ∀ (s : Finset (Fin r)) (hn : s.Nonempty),
      let V : Set (ℝ × ℝ) := ↑(s.image x)
      let F := ∫ d, s.sup' hn (fun j => direction d (x j)) ∂directionMeasure
      F = price (f '' V) ∧
      (∃ (p : ℕ → ℝ × ℝ) (n : ℕ), boundaryOrder51 p n ∧
        boundarySites51 p n ⊆ V ∧ convexHull ℝ (boundarySites51 p n) = convexHull ℝ V ∧
        F = closedSum51 cartesianLength p n / 2) ∧
      (∀ a b : ℝ × ℝ, convexHull ℝ V = convexHull ℝ ({a,b} : Set (ℝ × ℝ)) →
        F = cartesianLength a b) := by
  intro s hn V F
  have hv : V.Finite := (s.image x).finite_toSet
  have hne : V.Nonempty := (hn.image x).to_set
  have hp := (n51_plane f iso price cost full insertTrivial wire collapse systems).2.1 V hv hne
  have eq : F = price (f '' V) := (directionFluxIntegral x s hn).trans hp.2.2.symm
  obtain ⟨_,_,_,boundary,_,seg,_⟩ :=
    n51 f iso price cost full insertTrivial wire collapse systems V hv hne
  refine ⟨eq,?_,fun a b h => eq.trans ((seg a b h).trans (iso a b))⟩
  obtain ⟨p,n,hp,hs,hc,he⟩ := boundary
  exact ⟨p,n,hp,hs,hc,eq.trans he⟩

#print axioms n50_flux
#print axioms n50_flux_normalization
end
end Q484.Spectral
