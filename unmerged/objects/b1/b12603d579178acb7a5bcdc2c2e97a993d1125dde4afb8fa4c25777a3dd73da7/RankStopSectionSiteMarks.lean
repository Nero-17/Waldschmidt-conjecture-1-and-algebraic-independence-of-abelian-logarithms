import Q484.HeightFull.RankStopSectionProjection
import Q484.Height.WeierstrassAction
namespace Q484.Height
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Readout
open WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1700000
set_option maxRecDepth 9000
variable {I K L : Type} [Fintype I] [Field K] [Field L] [DecidableEq K] [DecidableEq L]
  [Algebra K L] {Ab : AbelianVariety K}
  {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]

theorem rankStopSectionSiteMarks
    (W : WeierstrassCurve.Affine K)
    (arrow : G ⟶ (∏ᶜ fun _ : I => Ab.variety))
    [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => Ab.variety) k)]
    (identify : schemePoints Ab.variety (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
    (P : I → W.Point) (free : LinearIndependent ℤ P)
    (Rstar : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (proj : (fun k => identify (mapFieldPoints (arrow ≫ Pi.π (fun _ : I => Ab.variety) k)
      (restrictPoints G (fieldPointArrow K L) Rstar))) =
      fun j => weierstrassBasePoint W L (P j))
    (mult : ℕ) (hm : 2 ≤ mult) :
    let marks : I → Ab.points := fun k => Additive.ofMul
      (Rstar.toMul ≫ arrow ≫ Pi.π (fun _ : I => Ab.variety) k)
    (∀ {F : Type} [Field F] [Algebra K F] (k : I),
      restrictPoints Ab.variety (fieldPointArrow K F) (marks k) =
        mapFieldPoints (arrow ≫ Pi.π (fun _ : I => Ab.variety) k)
          (restrictPoints G (fieldPointArrow K F) Rstar)) ∧
    LinearIndependent ℤ marks ∧ LinearIndependent ℤ (fun i => mult • marks i) := by
  intro marks
  have comm {F : Type} [Field F] [Algebra K F] (k : I) :
      restrictPoints Ab.variety (fieldPointArrow K F) (marks k) =
        mapFieldPoints (arrow ≫ Pi.π (fun _ : I => Ab.variety) k)
          (restrictPoints G (fieldPointArrow K F) Rstar) := by
    apply Additive.toMul.injective
    exact (Category.assoc (fieldPointArrow K F) Rstar.toMul (arrow ≫ Pi.π (fun _ : I => Ab.variety) k)).symm
  have lin : LinearIndependent ℤ marks := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha
    apply Fintype.linearIndependent_iff.mp free
    have hi : Function.Injective (weierstrassBasePoint W L) :=
      Point.map_injective (W' := W) (Algebra.ofId K L)
    apply hi
    have he (k : I) : identify (restrictPoints Ab.variety (fieldPointArrow K L) (marks k)) =
        weierstrassBasePoint W L (P k) := by rw [comm]; exact congrFun proj k
    rw [map_sum,map_zero]
    have h := congrArg (fun x => identify (restrictPoints Ab.variety (fieldPointArrow K L) x)) ha
    simpa only [map_sum,map_zsmul,map_zero,he] using h
  refine ⟨fun {_} _ _ => comm,lin,Fintype.linearIndependent_iff.mpr ?_⟩
  intro a ha i
  have h : ∑ j, (a j * (mult : ℤ)) • marks j = 0 := by
    simpa only [mul_smul,Int.natCast_zsmul] using ha
  exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp lin _ h i)).resolve_right (by omega)
#print axioms rankStopSectionSiteMarks
end Q484.Height
