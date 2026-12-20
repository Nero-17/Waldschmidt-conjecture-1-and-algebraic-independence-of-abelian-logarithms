import Q484.HeightFull.ActualPolarLawGeoOdd
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : C.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)

include rep in
theorem actualPolarDenseN7 [IrreducibleSpace C.variety.left]
    {uniform : ℂ →+ C.pointsOver ℂ} {S : ℂ → ℂ}
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (kernel : ∀ z, S z = 0 ↔ uniform z = 0) :
    Dense ((e ⁻¹ᵁ U K 2) : Set C.variety.left) := by
  have hn : ∃ z, S z ≠ 0 := by
    by_contra! h
    have hd := simple 0 (h 0)
    have heq : S = fun _ : ℂ => (0 : ℂ) := funext h
    rw [heq] at hd
    exact hd (by simp)
  obtain ⟨z,hz⟩ := hn
  have hy : uniform z ≠ 0 := fun h => hz ((kernel z).mpr h)
  obtain ⟨hp,_⟩ := actualPolarLawGeoAffine e u rep (uniform z) hy
  have hir : IrreducibleSpace C.variety.left := inferInstance
  rw [irreducibleSpace_def] at hir
  rw [dense_iff_inter_open]
  intro W hW hne
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,_,hw,hU⟩ := hir.2 W ((e ⁻¹ᵁ U K 2) : Set C.variety.left)
    hW (e ⁻¹ᵁ U K 2).isOpen ⟨x,Set.mem_univ _,hx⟩
    ⟨(uniform z).toMul.left (⊥ : PrimeSpectrum ℂ),Set.mem_univ _,hp⟩
  exact ⟨y,hw,hU⟩

#print axioms actualPolarDenseN7
end Q484.HeightFull
