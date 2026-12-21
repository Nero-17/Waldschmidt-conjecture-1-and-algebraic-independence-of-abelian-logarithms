import JActualEleventh20
namespace Q484.Height
variable {p : ℕ} [Fact p.Prime] {M Y V I : Type}
    [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup Y] [Module ℤ_[p] Y]
    [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
    [IsScalarTower ℤ_[p] ℚ_[p] V] [DecidableEq I]

open Filter Topology Q484.Signed
open scoped Classical
theorem twelfth20AxesCoordinates
    (W : WeierstrassCurve.Affine ℤ)
    {P : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) P)
    [TopologicalSpace (W.map (Int.castRingHom ℚ_[p])).Point]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] [CompactSpace Y] [T2Space Y]
    [TotallyDisconnectedSpace Y] (j : M →ₗ[ℤ_[p]] V) (φ : M →ₗ[ℤ_[p]] Y)
    (log : Y →ₗ[ℤ_[p]] ℚ_[p]) (f : V →ₗ[ℚ_[p]] ℚ_[p])
    (comm : ∀ x, f (j x) = log (φ x))
    (clear : ∀ v, ∃ (a : ℤ_[p]) (x : M), a ≠ 0 ∧ j x = a • v)
    (origin : BernardiOrigin W p)
    (ι : (W.map (Int.castRingHom ℚ_[p])).Point →+ Y)
    (openMap : IsOpenMap ι)
    (agree : ∀ᶠ A in 𝓝 0, log (ι A) = bernardiActualLog W p d A)
    (a : Module.Basis (Option I) ℤ_[p] M)
    (b : Module.Basis (Option I) ℚ_[p] V)
    (extend : ∀ k, j (a k) = b k) (last : f (b none) ≠ 0) :
    ∀ i : I, ∃ x : LinearMap.ker φ, a.repr x.val (some i) ≠ 0 ∧
      ∀ k : I, k ≠ i → a.repr x.val (some k) = 0 := by
  refine eleventh20AxesLocalImage W d j φ log f comm clear origin ι openMap agree
    (LinearMap.pi (fun i => (a.coord (some i)).comp (LinearMap.ker φ).subtype))
    (LinearMap.pi (fun i => b.coord (some i))) ?_ b last ?_ ?_
  · intro x i
    have he :
        (Algebra.linearMap ℤ_[p] ℚ_[p]).comp (a.coord (some i)) =
          ((b.coord (some i)).restrictScalars ℤ_[p]).comp j := by
      apply a.ext
      intro k
      change algebraMap ℤ_[p] ℚ_[p] (a.repr (a k) (some i)) =
        b.repr (j (a k)) (some i)
      rw [extend, a.repr_self, b.repr_self]
      by_cases hk : k = some i
      · subst k
        simp
      · simp [Finsupp.single_apply, hk, Ne.symm hk]
    exact DFunLike.congr_fun he x.val
  · funext i
    change b.repr (b none) (some i) = 0
    simp [Finsupp.single_apply]
  · intro i
    funext k
    change b.repr (b (some i)) (some k) = (Pi.single i 1 : I → ℚ_[p]) k
    by_cases h : i = k
    · subst k
      simp
    · simp [Finsupp.single_apply, Pi.single_apply, h, Ne.symm h]

#print axioms twelfth20AxesCoordinates
end Q484.Height

