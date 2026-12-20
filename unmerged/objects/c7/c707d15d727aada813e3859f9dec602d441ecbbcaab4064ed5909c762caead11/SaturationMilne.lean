import Q484.Curve25.SaturationFromIntroduction

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Module
open Q484.Main Q484.Spectral Q484.Tensor Q484.OneEquation
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2400000

/-- Milne's addition isogeny in characteristic zero. -/
def milneAddition25 (F : Type) [Field F] : Prop :=
  ∀ (P B : AbelianVariety F) (i : B.variety ⟶ P.variety) [IsMonHom i],
    IsClosedImmersion i.left →
    ∃ (C W : AbelianVariety F) (q : W.variety ⟶ B.variety)
      (t : W.variety ⟶ C.variety) (_hq : IsMonHom q) (_ht : IsMonHom t)
      (_h : IsLimit (BinaryFan.mk q t))
      (k : C.variety ⟶ P.variety) (_hk : IsMonHom k),
      Etale ((q ≫ i) * (t ≫ k)).left

theorem saturationFromMilne25 {k F : Type} [Field k] [CharZero k] [Field F] [CharZero F]
    [IsAlgClosed F] [Algebra F ℂ] [Algebra.IsAlgebraic ℚ F] [Algebra k F]
    [Algebra.IsAlgebraic k F] [Countable F] {d : ℕ}
    (A : AbelianVariety F) (B : AbelianVariety k) (iso : A.variety ≅ ambientBase B.variety F)
    [IsMonHom iso.hom] [IsMonHom iso.inv]
    (refs : ClassicalReferences)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25)
    (basis : Basis (Fin d) F (lieSpace A.variety A.origin))
    (p : ℕ) [Fact p.Prime] (embedding : F →+* PadicComplex p)
    (milne : milneAddition25 F) (E : SigmaExponential A basis)
    (full : E.full) (simple : sigmaGeoSimple A) [Module.Finite ℤ B.points]
    (small : finrank ℤ B.points < d) :
    letI := embedding.toAlgebra
    logPreimage (modelInclusion A B iso).range (A.basisLog basis p (PadicComplex p))
      (PadicComplex p) = divisionSet (modelInclusion A B iso).range := by
  refine saturationFromIntroduction25 A B iso refs extension comparison boundary plane
    basis p embedding ?_ E full simple small
  intro P X i hi hcl
  obtain ⟨C,W,q,t,hq,ht,h,k',hk,het⟩ := milne P X i hcl
  let j := BinaryFan.IsLimit.lift h (𝟙 X.variety) (1 : X.variety ⟶ C.variety)
  have jq : j ≫ q = 𝟙 X.variety := BinaryFan.IsLimit.lift_fst h _ _
  have jt : j ≫ t = 1 := BinaryFan.IsLimit.lift_snd h _ _
  refine ⟨W,j,q,(q ≫ i) * (t ≫ k'),hq,?_,jq,?_,het⟩
  · apply isMonHom_of_additive
    intro T x y
    change (x.toMul * y.toMul) ≫ ((q ≫ i) * (t ≫ k')) =
      (x.toMul ≫ ((q ≫ i) * (t ≫ k'))) * (y.toMul ≫ ((q ≫ i) * (t ≫ k')))
    rw [MonObj.comp_mul, MonObj.comp_mul, MonObj.comp_mul,
      MonObj.mul_comp, MonObj.mul_comp]
    ac_rfl
  · rw [MonObj.comp_mul, ← Category.assoc, jq, Category.id_comp,
      ← Category.assoc, jt, MonObj.one_comp, mul_one]

#print axioms saturationFromMilne25
end Q484.Curve
