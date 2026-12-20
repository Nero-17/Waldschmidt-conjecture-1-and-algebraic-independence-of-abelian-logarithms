import Q484.HeightFull.RankStopSectionSiteMarks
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

theorem rankStopSectionGeneratedMarks
    (W : WeierstrassCurve.Affine K)
    (arrow : G ⟶ (∏ᶜ fun _ : I => Ab.variety))
    [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => Ab.variety) k)]
    (identify : schemePoints Ab.variety (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
    (φ : Ab.points →+ W.Point) (inj : Function.Injective φ)
    (sur : Function.Surjective (fun a : Ab.points => φ a))
    (compat : ∀ a, identify (restrictPoints Ab.variety (fieldPointArrow K L) a) =
      weierstrassBasePoint W L (φ a))
    (P : I → W.Point) (free : LinearIndependent ℤ P)
    (Rstar : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (proj : (fun k => identify (mapFieldPoints (arrow ≫ Pi.π (fun _ : I => Ab.variety) k)
      (restrictPoints G (fieldPointArrow K L) Rstar))) =
      fun j => weierstrassBasePoint W L (P j))
    (mult : ℕ) (hm : 2 ≤ mult) :
    let marks : I → Ab.points := fun i => Function.surjInv sur (P i)
    (∀ {F : Type} [Field F] [Algebra K F] (k : I),
      restrictPoints Ab.variety (fieldPointArrow K F) (marks k) =
        mapFieldPoints (arrow ≫ Pi.π (fun _ : I => Ab.variety) k)
          (restrictPoints G (fieldPointArrow K F) Rstar)) ∧
    LinearIndependent ℤ (fun i => mult • marks i) ∧
    (∀ k, φ (Additive.ofMul (Rstar.toMul ≫ arrow ≫ Pi.π (fun _ : I => Ab.variety) k)) = P k) := by
  intro marks
  obtain ⟨comm,_,lin⟩ := rankStopSectionSiteMarks W arrow identify P free Rstar proj mult hm
  have value (k : I) : φ (Additive.ofMul (Rstar.toMul ≫ arrow ≫ Pi.π (fun _ : I => Ab.variety) k)) = P k := by
    apply (show Function.Injective (weierstrassBasePoint W L) from
      Point.map_injective (W' := W) (Algebra.ofId K L))
    rw [← compat, comm (F:=L)]
    exact congrFun proj k
  have eq : marks = fun k => Additive.ofMul (Rstar.toMul ≫ arrow ≫ Pi.π (fun _ : I => Ab.variety) k) := by
    funext k
    apply inj
    exact (Function.surjInv_eq sur (P k)).trans (value k).symm
  rw [eq]
  exact ⟨fun {_} _ _ => comm,lin,value⟩
#print axioms rankStopSectionGeneratedMarks
end Q484.Height

