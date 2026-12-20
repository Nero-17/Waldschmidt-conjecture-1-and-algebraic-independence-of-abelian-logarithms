import Q484.HeightComplex.MarkedSelfArchBase
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local Q484.Projection.ProjectiveChart
open Q484.AddGraph Q484.HeightComplex Q484.Main Q484.Curve Q484.HeightGrid WeierstrassCurve.Affine
open Q484.Height
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {C : AbelianVariety K}
local notation "BK" => schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))

theorem actionMilneMark (e : C.variety.left ⟶ space (Fin 3) K) (g₂ g₃ : K)
    [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).toAffine.IsElliptic]
    (u : C.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (φK : BK →+ (markedShort g₂ g₃).Point)
    (inj : Function.Injective φK)
    (compat : ∀ z x y h, φK z = .some x y h →
      ∃ hy : (markedSelfEquiv C.variety z).toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K 2,
        pivotRatios e 2 (markedSelfEquiv C.variety z) hy = ![x,y,1])
    (projC : ℂ →+ C.pointsOver ℂ) (log : (markedShort g₂ g₃).Point → ℂ)
    (lift : ∀ a, markedTransport (markedComplexCurve (F:=K) g₂ g₃) (u (projC (log a))) =
      markedMapPoint (algebraMap K ℂ) g₂ g₃ a)
    (P : BK) (hq : φK P ≠ 0) :
    restrictPoints C.variety (fieldPointArrow K ℂ) P = projC (log (φK P)) ∧
    restrictPoints C.variety (fieldPointArrow K ℂ) P ≠ 0 := by
  obtain ⟨embK,baseK⟩ := markedSelfArchBase e g₂ g₃ u rep φK inj compat
  let f := u.trans (markedTransport (markedComplexCurve (F:=K) g₂ g₃))
  let bm := f.symm.toAddMonoidHom.comp (markedMapPoint (algebraMap K ℂ) g₂ g₃)
  have hmark : projC (log (φK P)) = bm (φK P) := f.eq_symm_apply.mpr (lift _)
  exact ⟨(baseK P).symm.trans hmark.symm, by
    rw [← baseK P]
    exact (map_ne_zero_iff bm embK).mpr hq⟩

#print axioms actionMilneMark
end Q484.HeightFull
