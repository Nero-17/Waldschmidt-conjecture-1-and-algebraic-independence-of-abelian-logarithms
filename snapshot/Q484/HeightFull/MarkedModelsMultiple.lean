import Q484.HeightFull.MarkedAllPointsField
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
namespace Q484.Height
open NumberField hiding rootDiscr
open Q484.Geometry Q484.Readout Q484.Division Q484.Upper IntermediateField
variable {K Ω I : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  [IsAlgClosed Ω] [LinearOrder I] [Fintype I]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

theorem marked_models_multiple (N : ℕ)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (i : (PairIndex I → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω)) (T : Finset ℕ)
    (models : HasModelsOutside G B N R i p T) (n : ℤ) :
    HasModelsOutside G B N (n • R) i p T := by
  intro l hl ht hd v hv hvp H O ring domain dvr hensel closed char alg frac base compat he
  cases models l hl ht hd v hv hvp H O base compat he with
  | mk X Y Z π sections torusO projO product project inj exactO j k hk comm toric r integral
      generic extension =>
    refine LocalPresentation.mk X Y Z π sections torusO projO product project inj exactO
      j k hk comm toric (n • r) ?_ generic extension
    rw [map_zsmul, map_zsmul, map_zsmul, integral]

#print axioms marked_models_multiple
end Q484.Height
