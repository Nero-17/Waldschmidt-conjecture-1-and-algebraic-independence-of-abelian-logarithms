import Q484.HeightFull.ChosenTowerStageInput
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Height Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
noncomputable section
variable {L F : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field F] [Algebra L F]
    {A : AbelianVariety L} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (c g₂ : L) (data : MarkedArchClassical E e s c g₂)
    {N : ℕ} [NeZero N] (σ : F →ₐ[L] ℂ)

variable (k : Fin E.degree)
open Q484.Quant
variable {I : Type} {J : I → Type} [∀ i, IsEmpty (J i)]


theorem chosenIntegralG₂ (M : WeierstrassCurve ℤ) :
    algebraMap ℚ L ((M.map (algebraMap ℤ ℚ)).c₄ / 12) =
      (M.map (algebraMap ℤ L)).c₄ / 12 := by
  rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₄, map_div₀]
  simp

theorem chosenActualConjugates [NumberField F] [IsScalarTower ℚ L F]
    (deg : E.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (hζ : ∀ u, data.S u ≠ 0 → HasDerivAt data.ζ (-data.X u) u)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (hp : ∀ v : ℤ × ℤ, Ω (v.1,v.2) = (data.Λ v,data.quasi v))
    (τ : F →ₐ[ℚ] ℂ) (hτ : ∀ x : L, τ (algebraMap L F x) = algebraMap L ℂ x)
    (β₀ : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)
    (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (Wbase : WeierstrassCurve ℚ) (hg₂ : algebraMap ℚ L (Wbase.c₄ / 12) = g₂) :
    let curve := chosenTowerChart (J:=J) E e s c g₂ data hζ
    let coord := chosenTowerCoord (N:=N) (F:=F) E e s c k
    (∀ g : F ≃ₐ[L] F, let ρ := orbitEmbedding τ g
      ∃ (β' : killedBy N (killedBy N (E.ambientPoints F)) ≃+ ZMod N × ZMod N)
        (root' : ZMod N ≃+ killedBy N (Additive Fˣ))
        (incl : killedBy N (E.ambientPoints F) →+ E.ambientPoints ℂ),
        ρ ((root' 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / (N:ℂ)) ∧
        (∀ v : ℤ × ℤ, incl (β'.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val =
          data.expV (Ω ((v.1:ℂ)/N,(v.2:ℂ)/N))) ∧
        (∀ v z t, v ≠ 0 → data.expV (z,t) = incl v →
          curve.S z ≠ 0 ∧ ∀ r : Fin 3, ρ (coord v r) = ![t - curve.ζ z, curve.X z, curve.Y z] r)) ∧
    (∀ g : F ≃ₐ[L] F, orbitEmbedding τ g (algebraMap ℚ F (Wbase.c₄/12)) = curve.g₂) := by
  refine ⟨(chosenTowerStageInput (J:=J) E e s c g₂ data k deg hc hs hζ Ω hp τ hτ β₀ root).2, ?_⟩
  intro g
  change τ (g (algebraMap ℚ F (Wbase.c₄/12))) = algebraMap L ℂ g₂
  rw [IsScalarTower.algebraMap_apply ℚ L F, hg₂, g.commutes, hτ]
#print axioms chosenIntegralG₂
#print axioms chosenActualConjugates
end
end Q484.HeightFull
