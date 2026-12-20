import Q484.HeightFull.MarkedArchAffine
import Q484.HeightFull.MarkedArchProjected
import Q484.HeightComplex.MarkedSelfEquiv
namespace Q484.HeightComplex
open Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open WeierstrassCurve.Affine Q484.Height Q484.HeightGrid
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F]
    [Algebra L ℂ] [Algebra F ℂ] [IsScalarTower L F ℂ] {A : AbelianVariety L}
    (e : A.variety.left ⟶ space (Fin 3) L)
    (g₂ g₃ : L)
set_option quotPrecheck false
open Q484.Main Q484.Curve
local notation "W₀" => (((markedShort g₂ g₃).baseChange L).baseChange ℂ).toAffine

theorem markedSelfArchBase [(W₀).IsElliptic] (u : A.pointsOver ℂ ≃+ (W₀).Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple W₀, tripleToAffine W₀ P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (φK : A.points →+ (markedShort g₂ g₃).Point)
    (inj : Function.Injective φK)
    (compat : ∀ z x y h, φK z = .some x y h →
      ∃ hy : (markedSelfEquiv A.variety z).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U L 2,
        pivotRatios e 2 (markedSelfEquiv A.variety z) hy = ![x,y,1]) :
    let baseMap := (u.trans (markedTransport (markedComplexCurve (F:=L) g₂ g₃))).symm.toAddMonoidHom.comp
      (markedMapPoint (algebraMap L ℂ) g₂ g₃)
    Function.Injective baseMap ∧ ∀ a, baseMap (φK a) = restrictPoints A.variety (fieldPointArrow L ℂ) a := by
  intro baseMap
  let move := markedTransport (markedComplexCurve (F:=L) g₂ g₃)
  refine ⟨(u.trans move).symm.injective.comp (markedMapPoint_injective _ _ _),?_⟩
  intro a
  change (u.trans move).symm (markedMapPoint (algebraMap L ℂ) g₂ g₃ (φK a)) = _
  apply (u.trans move).symm_apply_eq.mpr
  change _ = move (u _)
  cases eq : φK a with
  | zero =>
    have hx := (map_eq_zero_iff φK inj).mp eq
    subst a
    rw [show (Point.zero : (markedShort g₂ g₃).Point) = 0 from rfl]
    simp
  | some x y h =>
    obtain ⟨hy,hc⟩ := compat a x y h eq
    let τ := IsScalarTower.toAlgHom L L ℂ
    let b := markedSelfEquiv A.variety a
    let v := restrictPoints A.variety (changeArrow τ) b
    have ev : restrictPoints A.variety (fieldPointArrow L ℂ) a = v := by
      apply Additive.toMul.injective
      apply Over.OverMorphism.ext
      change fieldSpecMap L ℂ ≫ a.toMul.left = fieldSpecMap L ℂ ≫ fieldSpecMap L L ≫ a.toMul.left
      rw [markedSelfMap,Category.id_comp]
    have hm := (change_mem τ (e ⁻¹ᵁ U L 2) b.toMul).mpr hy
    have hv : pivotRatios e 2 v hm = ![algebraMap L ℂ x,algebraMap L ℂ y,1] := by
      funext j
      have he : τ (pivotRatios e 2 b hy j) = pivotRatios e 2 v hm j :=
        change_eval τ _ b.toMul hy hm _
      rw [← he]
      unfold b
      rw [hc]
      fin_cases j <;> simp [τ]
    obtain ⟨h',hu⟩ := markedArchProjectedSome e u rep v _ _ hm hv
    rw [ev,hu]
    apply markedPoint_unique two_ne_zero
    · rw [map_eq_zero_iff _ (markedMapPoint_injective _ _ _),map_eq_zero_iff _ move.injective]
      constructor <;> intro h0 <;> cases h0
    · unfold move
      rw [markedTransport_x,markedMapPoint_X]
      rfl
    · unfold move
      rw [markedTransport_y,markedMapPoint_Y]
      change algebraMap L ℂ (2*y) = 2 * algebraMap L ℂ y
      rw [map_mul,map_ofNat]
#print axioms markedSelfArchBase
end Q484.HeightComplex
