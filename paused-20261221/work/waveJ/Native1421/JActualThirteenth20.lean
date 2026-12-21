import JActualTwelfth20
namespace Q484.Height
variable {p : ℕ} [Fact p.Prime] {M Y V I : Type}
    [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup Y] [Module ℤ_[p] Y]
    [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
    [IsScalarTower ℤ_[p] ℚ_[p] V] [DecidableEq I]

open Filter Topology Q484.Signed
open scoped Classical
theorem thirteenth20IntegralAxes [Fintype I]
    (W : WeierstrassCurve.Affine ℤ)
    {P : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) P)
    [TopologicalSpace (W.map (Int.castRingHom ℚ_[p])).Point]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] [CompactSpace Y] [T2Space Y]
    [TotallyDisconnectedSpace Y] (j : M →ₗ[ℤ_[p]] V) (φ : M →ₗ[ℤ_[p]] Y)
    (log : Y →ₗ[ℤ_[p]] ℚ_[p]) (f : V →ₗ[ℚ_[p]] ℚ_[p])
    (comm : ∀ x, f (j x) = log (φ x))
    (origin : BernardiOrigin W p)
    (ι : (W.map (Int.castRingHom ℚ_[p])).Point →+ Y)
    (openMap : IsOpenMap ι)
    (agree : ∀ᶠ A in 𝓝 0, log (ι A) = bernardiActualLog W p d A)
    (a : Module.Basis (Option I) ℤ_[p] M)
    (b : Module.Basis (Option I) ℚ_[p] V)
    (extend : ∀ k, j (a k) = b k) (last : f (b none) ≠ 0) :
    ∀ i : I, ∃ x : LinearMap.ker φ, a.repr x.val (some i) ≠ 0 ∧
      ∀ k : I, k ≠ i → a.repr x.val (some k) = 0 := by
  refine twelfth20AxesCoordinates W d j φ log f comm ?_ origin ι openMap agree a b extend last
  intro v
  obtain ⟨c,hc⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ_[p])
    Finset.univ (fun k => b.repr v k)
  have h (k : Option I) : ∃ z : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] z = c.val • b.repr v k :=
    hc k (Finset.mem_univ _)
  choose z hz using h
  refine ⟨c.val, ∑ k, z k • a k, nonZeroDivisors.ne_zero c.property, ?_⟩
  calc
    j (∑ k, z k • a k) = ∑ k, c.val • (b.repr v k • b k) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul, extend, ← IsScalarTower.algebraMap_smul ℚ_[p] (z k) (b k),
        hz, smul_assoc]
    _ = c.val • v := by rw [← Finset.smul_sum, b.sum_repr]

#print axioms thirteenth20IntegralAxes
end Q484.Height
