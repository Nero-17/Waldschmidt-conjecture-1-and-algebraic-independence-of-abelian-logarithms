import Q484.HeightFull.MarkedUnitOrbitNatural
import Q484.HeightComplex.FactorModeColumns
import Q484.HeightFull.ActionProductLift
import Q484.Height.WeierstrassAction

namespace Q484.Height
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open Q484.HeightFull ComplexFactor WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2000000

variable {I K L : Type} [LinearOrder I] [Field K] [DecidableEq K]
    [Field L] [Algebra K L] [DecidableEq L] [IsGalois K L]

def actionPairEquiv (I : Type) [LinearOrder I] : (Σ i : I, upperMarks i) ≃ PairIndex I where
  toFun a := ⟨(a.1,a.2.val),a.2.property⟩
  invFun j := ⟨j.val.1,⟨j.val.2,j.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype I] {B G : Over (Spec (.of K))}
    [GrpObj B] [IsCommMonObj B] [GrpObj G] [IsCommMonObj G]
    (W : WeierstrassCurve.Affine K)
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))

private theorem actionPair_fixed (x : L) (h : ∀ g : L ≃ₐ[K] L, g x = x) :
    ∃ z : K, algebraMap K L z = x := by
  apply IntermediateField.mem_bot.mp
  rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField K L),
    IntermediateField.mem_fixedField_iff]
  exact fun g _ => h g

theorem actionGroundIdentify
    (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
    (hb : letI := weierstrassAction W L
          ∀ (g : L ≃ₐ[K] L) y, identify (g • y) = g • identify y) :
    ∃ φ₀ : schemePoints B O →+ W.Point, ∀ x,
      weierstrassBasePoint W L (φ₀ x) = identify (restrictPoints B (fieldPointArrow K L) x) := by
  letI := weierstrassAction W L
  have inj : Function.Injective (weierstrassBasePoint W L) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x h
    cases x with
    | zero => rfl
    | some _ _ _ => cases h
  let a := identify.toAddMonoidHom.comp (restrictPoints B (fieldPointArrow K L))
  have rational (z : Point (W.baseChange L)) (h : ∀ g : L ≃ₐ[K] L, g • z = z) :
      ∃ x, weierstrassBasePoint W L x = z := by
    cases z with
    | zero => exact ⟨0,rfl⟩
    | some x y hp =>
      have xy (g : L ≃ₐ[K] L) : g x = x ∧ g y = y := by
        have he := h g
        change Point.map (W' := W) g.toAlgHom (Point.some x y hp) = Point.some x y hp at he
        rw [Point.map_some, Point.some.injEq] at he
        exact he
      obtain ⟨u,rfl⟩ := actionPair_fixed x (fun g : L ≃ₐ[K] L => (xy g).1)
      obtain ⟨v,rfl⟩ := actionPair_fixed y (fun g : L ≃ₐ[K] L => (xy g).2)
      exact ⟨.some u v ((W.map_nonsingular (algebraMap K L).injective u v).mp hp),rfl⟩
  have fixed (x : schemePoints B O) (g : L ≃ₐ[K] L) : g • a x = a x := by
    change g • identify (restrictPoints B (fieldPointArrow K L) x) = identify _
    rw [← hb,smul_extendPoints]
  choose φ hφ using fun x => rational (a x) (fixed x)
  refine ⟨AddMonoidHom.mk' φ ?_,hφ⟩
  intro x y
  apply inj
  rw [map_add,hφ,hφ,hφ,map_add]

theorem actionPairLabels
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => B) k)]
    (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
    (hb : letI := weierstrassAction W L
          ∀ (g : L ≃ₐ[K] L) y, identify (g • y) = g • identify y)
    (R : schemePoints G O) (P : I → W.Point)
    (proj : ((fun k => identify (mapFieldPoints (arrow ≫ Pi.π (fun _ : I => B) k)
      (restrictPoints G (fieldPointArrow K L) R)))) =
      fun j => weierstrassBasePoint W L (P j)) :
    ∃ φ₀ : schemePoints B O →+ W.Point,
      (∀ x, weierstrassBasePoint W L (φ₀ x) = identify (restrictPoints B (fieldPointArrow K L) x)) ∧
      (∀ i : I, ∀ j : upperMarks i, φ₀ (markedGroundMap (arrow ≫ Pi.π (fun _ : I => B) j.val) R) = P j.val) ∧
      ∀ i, φ₀ (markedGroundMap (arrow ≫ Pi.π (fun _ : I => B) i) R) = P i := by
  obtain ⟨φ₀,hφ⟩ := actionGroundIdentify W identify hb
  have main (i : I) : φ₀ (markedGroundMap (arrow ≫ Pi.π (fun _ : I => B) i) R) = P i := by
    have inj : Function.Injective (weierstrassBasePoint W L) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro x h
      cases x with
      | zero => rfl
      | some _ _ _ => cases h
    apply inj
    rw [hφ,markedOrbitNatural]
    exact congrFun proj i
  exact ⟨φ₀,hφ,fun _ j => main j.val,main⟩

#print axioms actionPairLabels
end Q484.Height
