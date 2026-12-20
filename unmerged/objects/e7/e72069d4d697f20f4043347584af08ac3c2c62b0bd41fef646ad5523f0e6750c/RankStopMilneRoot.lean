import Q484.HeightFull.RankStopRoot
import Q484.HeightComplex.FactorModeColumns
namespace Q484.HeightFull
open Q484.Height Q484.Height.ComplexFactor Q484.Geometry Q484.Readout Q484.Height.IntegralTorus
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

variable {K F I : Type} [Field K] [Field F] [Algebra K F] [LinearOrder I]
    {N : ℕ} [NeZero N]
private abbrev milneLabelPair (i : I) (j : upperMarks i) : PairIndex I := ⟨(i,j.val),j.property⟩

theorem rankStopMilneRoot {G G₀ B : Over (Spec (.of K))}
    [GrpObj G] [IsCommMonObj G] [GrpObj G₀] [IsCommMonObj G₀]
    [GrpObj B] [IsCommMonObj B]
    {torus : PairIndex I → Over (Spec (.of K))}
    [∀ j, GrpObj (torus j)] [∀ j, IsCommMonObj (torus j)]
    (r₀ : G ⟶ G₀) [IsMonHom r₀]
    (v : ∀ j, G₀ ⟶ torus j) [∀ j, IsMonHom (v j)]
    (torBase : ∀ j, torus j ⟶ B) [∀ j, IsMonHom (torBase j)]
    (incl : ∀ j, schemeTorus K Unit ⟶ torus j)
    (κ : ∀ i j, (mapFieldPoints (L:=F) (torBase (milneLabelPair i j))).ker ≃+ Additive Fˣ)
    (hi : ∀ i j a, ((κ i j).symm a).val.toMul =
      unitPoint K F Unit (fun _ => a) ≫ incl (milneLabelPair i j))
    (basis : killedBy N (schemePoints G (Over.mk (fieldSpecMap K F))) ≃+ TorsionCoords I N)
    (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    (lift : ∀ b, (basis b).1 = 0 → ∀ (i : I) (j : upperMarks i),
      mapFieldPoints (r₀ ≫ v (milneLabelPair i j)) b.val =
        ((κ i j).symm (root ((basis b).2 (milneLabelPair i j))).val).val) :
    ∀ b, (basis b).1 = 0 → ∀ j,
      (mapFieldPoints (r₀ ≫ v j) b.val).toMul =
        unitPoint K F Unit (fun _ => (root ((basis b).2 j)).val) ≫ incl j := by
  rintro b hb ⟨⟨i,j⟩,hij⟩
  exact (congrArg Additive.toMul (lift b hb i ⟨j,hij⟩)).trans (hi i ⟨j,hij⟩ _)

#print axioms rankStopMilneRoot
end Q484.HeightFull


