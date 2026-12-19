import Q484.HeightFull.MarkedArchAffine
import Q484.HeightFull.MarkedArchProjected
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open WeierstrassCurve.Affine Q484.Height Q484.HeightGrid
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {L F : Type} [Field L] [NumberField L] [Field F] [CharZero F] [DecidableEq F] [Algebra L F]
    [Algebra L ℂ] [Algebra F ℂ] [IsScalarTower L F ℂ] {A : AbelianVariety L}
    (e : A.variety.left ⟶ space (Fin 3) L)
    (g₂ g₃ : L)
set_option quotPrecheck false
open Q484.Main Q484.Curve
local notation "W₀" => (((markedShort g₂ g₃).baseChange L).baseChange ℂ).toAffine


private theorem orbitTransportAffine23 (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F)) (compat : ∀ z x y h, aff z = .some x y h → ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1]) (τ : F →ₐ[L] ℂ) (b : A.pointsOver F) (x y : F) (h) (eq : aff b = .some x y h) :
    let p := restrictPoints A.variety (changeArrow τ) b
    ∃ hy : p.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U L 2,
      pivotRatios e 2 p hy = ![τ x,τ y,1] := by
  intro p
  obtain ⟨hy,hc⟩ := compat b x y h eq
  have hm := (change_mem τ (e ⁻¹ᵁ U L 2) b.toMul).mpr hy
  refine ⟨hm,?_⟩
  funext j
  have he : τ (pivotRatios e 2 b hy j) = pivotRatios e 2 p hm j :=
    change_eval τ _ b.toMul hy hm _
  rw [← he,hc]
  fin_cases j <;> simp

theorem orbitTransportPsi23 [(W₀).IsElliptic] (u : A.pointsOver ℂ ≃+ (W₀).Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple W₀, tripleToAffine W₀ P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1]) :
    let moveL := markedTransport (markedComplexCurve (F:=L) g₂ g₃)
    let moveF := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let ψ₀ := moveF.trans (moveL.symm.trans u.symm)
    ∀ x, ψ₀ (complexPointEmbedding (markedShort g₂ g₃) F (aff x)) =
      restrictPoints A.variety (changeArrow (IsScalarTower.toAlgHom L F ℂ)) x := by
  intro moveL moveF ψ₀ x
  let τ := IsScalarTower.toAlgHom L F ℂ
  change u.symm (moveL.symm (moveF (complexPointEmbedding (markedShort g₂ g₃) F (aff x)))) = _
  apply u.symm_apply_eq.mpr
  apply moveL.symm_apply_eq.mpr
  cases eq : aff x with
  | zero =>
    have hx := (map_eq_zero_iff aff inj).mp eq
    subst x
    rw [show (Point.zero : ((markedShort g₂ g₃).baseChange F).Point) = 0 from rfl]
    simp
  | some a b h =>
    obtain ⟨hy,hc⟩ := orbitTransportAffine23 e g₂ g₃ aff compat τ x a b h eq
    obtain ⟨h',hv⟩ := markedArchProjectedSome e u rep _ _ _ hy hc
    rw [hv]
    apply markedPoint_unique two_ne_zero
    · rw [map_eq_zero_iff _ moveF.injective,map_eq_zero_iff _ moveL.injective,
        map_eq_zero_iff _ (complexPointEmbedding_injective _ _)]
      constructor <;> intro h0 <;> cases h0
    · unfold moveF moveL
      rw [markedTransport_x,markedTransport_x]
      rfl
    · unfold moveF moveL
      rw [markedTransport_y,markedTransport_y]
      rfl

theorem pairRealOrbitTransport23 [(W₀).IsElliptic] (u : A.pointsOver ℂ ≃+ (W₀).Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple W₀, tripleToAffine W₀ P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1]) :
    let moveL := markedTransport (markedComplexCurve (F:=L) g₂ g₃)
    let moveF := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let uD := (moveF.trans (moveL.symm.trans u.symm)).symm
    ∀ x, uD (restrictPoints A.variety (changeArrow (IsScalarTower.toAlgHom L F ℂ)) x) =
      complexPointEmbedding (markedShort g₂ g₃) F (aff x) := by
  intro moveL moveF uD x
  apply (moveF.trans (moveL.symm.trans u.symm)).injective
  unfold uD
  rw [AddEquiv.apply_symm_apply]
  exact (orbitTransportPsi23 e g₂ g₃ u rep aff inj compat x).symm

#print axioms pairRealOrbitTransport23
end Q484.HeightFull