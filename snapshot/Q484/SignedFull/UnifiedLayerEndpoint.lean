import Q484.SignedFull.UnifiedStrict
import Q484.SignedFull.UnifiedPerfect
namespace Q484.Signed

set_option maxHeartbeats 2500000
theorem signedArithmeticEndpoint.ofLayerDuality
    {G M J : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup J] {p : ℕ} [Fact p.Prime] [Module (PowerSeries ℤ_[p]) J]
    {U V : ℕ → Type*} [∀ n, AddCommGroup (U n)] [∀ n, AddCommGroup (V n)]
    (up : ∀ n m, n ≤ m → U n →+ U m) [DirectedSystem U (up · · ·)]
    (down : ∀ n, V (n+1) →+ V n) (proj : ∀ n, J →+ V n)
    (f : ∀ n, V n →+ U n →+ ZMod (p ^ n))
    (adj : ∀ n t w, f (n+1) t (up n (n+1) (Nat.le_succ n) w) =
      ↑(p * (f n (down n t) w).val))
    (compat : ∀ n j, down n (proj (n+1) j) = proj n j)
    (finiteDuality : ∀ n, Function.Bijective (kummerCirclePair p n (f n)))
    (inverseLimit : ∀ v : ∀ n, V n, (∀ n, down n (v (n+1)) = v n) →
      ∃ j : J, ∀ n, proj n j = v n)
    (N : Subgroup G) [N.Normal] (A : AddSubgroup (N → M))
    (locInf : (N → M) → DirectLimit U up)
    (col : Fin 2 → J →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (hloc : ∀ a b, a ∈ signedCocycles N M → b ∈ signedCocycles N M →
      locInf (a + b) = locInf a + locInf b)
    (u : (PowerSeries ℤ_[p])ˣ)
    (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
    (a : ℤ) (hp : 2 < p) (ha : (p : ℤ) ∣ a)
    (hz : ∀ m, locInf (signedCoboundary N M m) = 0) :
    let tate := (selmerSignedPairing p up down proj f adj compat).choose
    let away := cyclotomicAway N A
    let B := fun j => selmerSignedGroup away locInf tate (col j) hloc
    ∀ (σ : ∀ i, ↥(B i) ≃+ ↥(B i))
      [∀ i, Module (PowerSeries ℤ_[p]) (KummerChar (B i))]
      (ξ : Fin 2 → PowerSeries ℤ_[p]) (Sha : Type*) [Nonempty Sha]
      (_ : signedArithmeticEndpoint N A locInf tate col hloc u Wq a hp ha hz σ ξ Sha)
      (hr : 0 < Module.finrank ℤ Wq.Point)
      (_ : u.val * (PowerSeries.X + 1) = 1)
      (_ : ∀ i (χ : KummerChar (B i)) (x : B i),
        ((PowerSeries.X : PowerSeries ℤ_[p]) • χ) (σ i x) + χ (σ i x) = χ x),
      ∃ perfect : Function.Surjective tate,
      ∃ _ : Module (PowerSeries ℤ_[p]) (KummerChar (selmerStrictGroup away locInf hloc)),
      signedRowDirectionFrob Wq p a J col away locInf hloc tate hz σ ξ Sha hp ha perfect hr := by
  intro tate away B σ _ ξ Sha _ run hr hu pairing
  have perfect : Function.Surjective tate :=
    unified_tate_surjective up down proj f adj compat finiteDuality inverseLimit
  exact ⟨perfect,run hr perfect hu pairing⟩

#print axioms signedArithmeticEndpoint.ofLayerDuality
end Q484.Signed
