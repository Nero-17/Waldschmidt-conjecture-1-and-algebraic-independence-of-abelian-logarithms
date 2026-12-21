import JActualFifth20
import JActualTenth20
import Q484.Height.BernardiShrink
import Q484.Height.BernardiActualTopology
namespace Q484.Height
variable {p : ℕ} [Fact p.Prime] {M Y V I : Type}
    [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup Y] [Module ℤ_[p] Y]
    [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
    [IsScalarTower ℤ_[p] ℚ_[p] V] [DecidableEq I]

open Filter Topology Q484.Signed
open scoped Classical
theorem eleventh20AxesLocalImage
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
    (π : LinearMap.ker φ →ₗ[ℤ_[p]] (I → ℤ_[p]))
    (proj : V →ₗ[ℚ_[p]] (I → ℚ_[p]))
    (compat : ∀ x : LinearMap.ker φ, ∀ i,
      algebraMap ℤ_[p] ℚ_[p] (π x i) = proj (j x.val) i)
    (b : Module.Basis (Option I) ℚ_[p] V) (last : f (b none) ≠ 0)
    (drop : proj (b none) = 0)
    (axes : ∀ i, proj (b (some i)) = Pi.single i 1) :
    ∀ i, ∃ x : LinearMap.ker φ, π x i ≠ 0 ∧ ∀ k, k ≠ i → π x k = 0 := by
  refine fine20AxisWitness j φ log f comm clear ?_ π proj compat b last drop axes
  have hzero : ∀ᶠ y in 𝓝 (0 : Y), log y = 0 → y = 0 := by
    have h := (tenth20CompletedKernel W p d origin).and agree
    obtain ⟨V,hV,ho,h0⟩ := mem_nhds_iff.mp h
    have hmem : (0 : Y) ∈ ι '' V := ⟨0,h0,map_zero ι⟩
    filter_upwards [(openMap _ ho).mem_nhds hmem] with y hy
    obtain ⟨A,hA,rfl⟩ := hy
    intro hz
    obtain ⟨hker,he⟩ := hV hA
    rw [hker (he.symm.trans hz), map_zero]
  obtain ⟨U,hu,hsub⟩ := bernardi_shrink (V := {y : Y | log y = 0 → y = 0}) hzero
  letI : Finite (Y ⧸ U) := U.quotient_finite_of_isOpen hu
  letI := Fintype.ofFinite (Y ⧸ U)
  let n := Fintype.card (Y ⧸ U)
  have hn : 0 < n := Fintype.card_pos
  intro y hy
  have hq : QuotientAddGroup.mk' U (n • y) = 0 := by
    rw [map_nsmul]
    exact card_nsmul_eq_zero
  have hm : n • y ∈ U := (QuotientAddGroup.eq_zero_iff _).mp hq
  have hz : n • y = 0 := hsub hm (by rw [map_nsmul, hy, smul_zero])
  refine ⟨(n : ℤ_[p]), Nat.cast_ne_zero.mpr hn.ne', ?_⟩
  simpa only [Nat.cast_smul_eq_nsmul] using hz

#print axioms eleventh20AxesLocalImage
end Q484.Height
