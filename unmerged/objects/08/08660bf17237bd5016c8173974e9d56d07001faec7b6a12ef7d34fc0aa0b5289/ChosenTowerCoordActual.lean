import Q484.HeightFull.ChosenTowerCoordBounds
import Q484.HeightComplex.RankArchDiskBetti
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Height Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
open Q484.Crystal Q484.CrystalFull Q484.Main Q484.Scales Filter
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

theorem chosenTowerCoordActual {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra L ℂ]
    (W : WeierstrassCurve K)
    (input : ∀ σ : K →+* ℂ, ∃ P, SignedPointPeriod (W.map σ) P)
    (hw1 : IsIntegral ℤ W.a₁) (hw2 : IsIntegral ℤ W.a₂)
    (hw3 : IsIntegral ℤ W.a₃) (hw4 : IsIntegral ℤ W.a₄)
    (hw6 : IsIntegral ℤ W.a₆) (r s₀ : ℕ)
    {A : AbelianVariety L} (Ext : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ Ext.total) (c : L) (k : Fin Ext.degree)
    (he : e ≫ projection (Fin 3) L = A.variety.hom) (a d : L)
    (image : Set.range e = ↑(vectorCubicSet a d))
    (g₂ : L) (data : MarkedArchClassical Ext e s c g₂)
    (deg : Ext.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ Ext.projection = standardMap A e i) :
    ∀ᶠ m : ℕ in atTop, let N := m^(2*r)
    ∀ [NeZero N] {F : Type} [Field F] [NumberField F] [Algebra K F]
      [Algebra L F] [DecidableEq F] (σ : F →ₐ[L] ℂ),
      let E := (W.baseChange F).toAffine
      ∀ (D : WeierstrassCurve.Affine F) [E.IsElliptic] [D.IsElliptic]
      (h1 : D.a₁ = 0) (h2 : D.a₂ = 0) (h3 : D.a₃ = 0)
      (h4 : D.a₄ = -E.c₄/48) (h6 : D.a₆ = -E.c₆/864)
      (aff : A.pointsOver F ≃+ D.Point)
      (compat : ∀ z x y h, aff z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
      (β : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)
      (root : ZMod N ≃+ killedBy N (Additive Fˣ)),
      let coord := chosenTowerCoord (N:=N) (F:=F) Ext e s c k
      (∀ t, ((root t).val.toMul : F) ^ N = 1) ∧
      (∀ P, N • P = 0 → ∀ j, IsIntegral ℤ (((12*N^4:ℕ):F)*coord P j)) ∧
      (∀ (τ : F →+* ℂ) P, N • P = 0 → ∀ j, ‖τ (coord P j)‖ ≤ Real.exp ((smoothR m)^2)) ∧
      0 ≤ (smoothR m)^2 ∧ (smoothR m)^2 ≤ (smoothR m)^(s₀+2) := by
  filter_upwards [chosenTowerCoordBounds W input hw1 hw2 hw3 hw4 hw6 r s₀] with m hm
  intro N nz F _ _ _ _ _ σ E D _ _ h1 h2 h3 h4 h6 aff compat β root coord
  letI : Algebra F ℂ := σ.toRingHom.toAlgebra
  have card : Nat.card (killedBy N D.Point) = N^2 := by
    rw [Nat.card_congr ((centerRestrict N aff).symm.trans β).toEquiv,
      Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card,pow_two]
  exact hm D card (centerRestrict N (gridModelEquiv E D h1 h2 h3 h4 h6))
    (rankArchDiskProj Ext e D aff N) coord root
    (rankArchDiskZero Ext e s c k D aff compat he a d image)
    (rankArchDiskXY Ext e s c k E D h1 h2 h3 h4 h6 aff compat)
    (chosenTowerCoordSlope Ext e s c g₂ data σ k deg hc hs)
#print axioms chosenTowerCoordActual
end Q484.HeightFull
