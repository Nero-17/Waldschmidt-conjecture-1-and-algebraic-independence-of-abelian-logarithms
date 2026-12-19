import Q484.JointCrystal.PairRealOrbitTransport23

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open WeierstrassCurve.Affine Q484.Height Q484.HeightGrid Q484.Main Q484.Curve
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {L F : Type} [Field L] [NumberField L] [Field F] [CharZero F] [DecidableEq F]
    [Algebra L F] [Algebra L ℂ] [Algebra F ℂ] [IsScalarTower L F ℂ] {A : AbelianVariety L}
    (e : A.variety.left ⟶ space (Fin 3) L) (g₂ g₃ : L)
local notation "W₀" => (((markedShort g₂ g₃).baseChange L).baseChange ℂ).toAffine

theorem pairRealArchExp23 [(W₀).IsElliptic] (u : A.pointsOver ℂ ≃+ (W₀).Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple W₀, tripleToAffine W₀ P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (aff : A.pointsOver F ≃+ Point ((markedShort g₂ g₃).baseChange F))
    (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
    (projC : ℂ →+ A.pointsOver ℂ) (Λ : ℤ × ℤ →+ ℂ) :
    let moveL := markedTransport (markedComplexCurve (F:=L) g₂ g₃)
    let moveF := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let proj := moveL.toAddMonoidHom.comp (u.toAddMonoidHom.comp projC)
    let uD := (moveF.trans (moveL.symm.trans u.symm)).symm
    let exp := moveF.symm.toAddMonoidHom.comp proj
    (∀ z, proj z = 0 ↔ ∃ a, Λ a = z) → Function.Surjective proj →
    (∀ z, exp z = uD (projC z)) ∧
    (∀ x, uD (restrictPoints A.variety (changeArrow (IsScalarTower.toAlgHom L F ℂ)) x) =
      complexPointEmbedding (markedShort g₂ g₃) F (aff x)) ∧
    (∀ z, exp z = 0 ↔ ∃ a, Λ a = z) ∧ Function.Surjective exp := by
  intro moveL moveF proj uD exp ker onto
  refine ⟨fun _ => rfl, pairRealOrbitTransport23 e g₂ g₃ u rep aff.toAddMonoidHom
    aff.injective compat, ?_, moveF.symm.surjective.comp onto⟩
  intro z
  change moveF.symm (proj z) = 0 ↔ _
  rw [map_eq_zero_iff _ moveF.symm.injective, ker]

#print axioms pairRealArchExp23
end Q484.HeightFull
