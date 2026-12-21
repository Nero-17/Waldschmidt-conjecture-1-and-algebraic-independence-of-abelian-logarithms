import JActualThirteenth20
namespace Q484.Height
variable {p : ℕ} [Fact p.Prime] {M Y V I : Type}
    [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup Y] [Module ℤ_[p] Y]
    [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
    [IsScalarTower ℤ_[p] ℚ_[p] V] [DecidableEq I]

open Matrix Filter Topology Q484.Signed
open scoped Classical
theorem fourteenth20SpecialBasis [Fintype I]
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
    (extend : ∀ k, j (a k) = b k) (last : f (b none) ≠ 0)
    {K L : Type} [Field K] [Field L] [CharZero K] [Algebra K L]
    (basis : Module.Basis I ℤ_[p] (LinearMap.ker φ))
    (G : Matrix I I L) (ht : Transcendental K G.det) :
    ∃ (e : Module.Basis I ℤ_[p] (LinearMap.ker φ)) (J : Matrix I I ℤ),
      (∀ i k, a.repr (e k).val (some i) = (J i k : ℤ_[p])) ∧ J.det ≠ 0 ∧
      Transcendental K (((Int.castRingHom L).mapMatrix J)ᵀ * G *
        (Int.castRingHom L).mapMatrix J).det := by
  let π : LinearMap.ker φ →ₗ[ℤ_[p]] (I → ℤ_[p]) :=
    LinearMap.pi (fun i => (a.coord (some i)).comp (LinearMap.ker φ).subtype)
  have inj : Function.Injective π := by
    intro x y he
    have hz : π (x - y) = 0 := by rw [map_sub, he, sub_self]
    have ho (i : I) : a.repr (x - y).val (some i) = 0 := congrFun hz i
    have hv := a.sum_repr (x - y).val
    rw [Fintype.sum_option] at hv
    simp only [ho, zero_smul, Finset.sum_const_zero, add_zero] at hv
    have hk : f (j (x - y).val) = 0 := by
      rw [comm, show φ (x - y).val = 0 from (x - y).property, map_zero]
    rw [← hv, map_smul, extend, ← IsScalarTower.algebraMap_smul ℚ_[p] _ (b none),
      map_smul, smul_eq_mul] at hk
    have hc := (map_eq_zero_iff _ (IsFractionRing.injective ℤ_[p] ℚ_[p])).mp
      ((mul_eq_zero.mp hk).resolve_right last)
    rw [hc, zero_smul] at hv
    exact sub_eq_zero.mp (Subtype.ext hv.symm)
  exact fine20AxisGram π inj
    (thirteenth20IntegralAxes W d j φ log f comm origin ι openMap agree a b extend last)
    basis G ht

#print axioms fourteenth20SpecialBasis
end Q484.Height

