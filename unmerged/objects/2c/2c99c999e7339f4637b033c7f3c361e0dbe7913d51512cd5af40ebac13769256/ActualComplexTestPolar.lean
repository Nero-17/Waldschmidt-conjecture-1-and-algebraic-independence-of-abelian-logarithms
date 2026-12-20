import Q484.HeightFull.ActualPolarLawWitness
import Q484.HeightFull.ActualPolarLawAffine
import Q484.HeightFull.DescendDense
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
theorem actualComplexTestPolar [IrreducibleSpace C.variety.left]
    (hb : (markedShort g₂ g₃).a₆ = algebraMap K ℂ b) :
    let O := (e ⁻¹ᵁ U K 2) ⊓ actionPolarOpen e b
    Dense (O : Set C.variety.left) ∧
    (0 : C.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ O ∧
    ∀ (y : C.pointsOver ℂ) (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O),
      y ≠ 0 ∧ ev (vectorOpenPoint C (actionPolarOpen e b) y hy.2) (actionPolarParam e b) ≠ 0 ∧
      ev (vectorOpenPoint C (actionPolarOpen e b) y hy.2)
        ((vectorOpenLE C (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2)) ≠ 0 := by
  intro O
  have he (y : C.pointsOver ℂ) : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2 ↔ y ≠ 0 := by
    obtain ⟨P,hP,i,hi,coord⟩ := rep y
    have hn : P.val i ≠ 0 := by
      intro h
      apply P.property.1
      funext j
      rw [coord j,h,zero_mul]
      rfl
    constructor
    · intro hm h
      rw [h,map_zero] at hP
      have hz : P.val 2 ≠ 0 := by
        rw [coord 2]
        exact mul_ne_zero hn ((affineCoord_ne (y.toMul.left ≫ e) i hi 2).mpr hm)
      change Point.toAffine (markedShort g₂ g₃) P.val = 0 at hP
      rw [Point.toAffine_of_Z_ne_zero ((ellipticTriple_iff _ _).mpr P.property) hz] at hP
      contradiction
    · intro hy
      apply (affineCoord_ne (y.toMul.left ≫ e) i hi 2).mp
      intro h
      apply hy
      apply u.injective
      rw [map_zero,← hP]
      exact Point.toAffine_of_Z_eq_zero (by rw [coord 2,h,mul_zero])
  obtain ⟨a,ha⟩ := actualPolarLawWitnessPoint u
  obtain ⟨y,hy,hne⟩ := actualPolarLawWitnessNear e u rep a ha (actionPolarOpen e b)
    (actionPolarOrigin e b u rep (0 : ℂ →+ C.pointsOver ℂ))
  have hO : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O := ⟨(he y).mpr hne,hy⟩
  refine ⟨?_,fun h => (he 0).mp h.1 rfl,?_⟩
  · apply dense_iff_inter_open.mpr
    rintro W hw ⟨x,hx⟩
    obtain ⟨irr⟩ := (inferInstance : PreirreducibleSpace C.variety.left)
    obtain ⟨z,_,hz⟩ := irr W (O : Set C.variety.left) hw O.isOpen
      ⟨x,Set.mem_univ _,hx⟩ ⟨_,Set.mem_univ _,hO⟩
    exact ⟨z,hz⟩
  · intro z hz
    have hn := (he z).mp hz.1
    exact ⟨hn,actionPolarNonzero e b u rep rfl hb z hz.2 hn,actualPolarLawWitnessW e b u rep z hz.2 hn⟩
#print axioms actualComplexTestPolar
end Q484.HeightFull
