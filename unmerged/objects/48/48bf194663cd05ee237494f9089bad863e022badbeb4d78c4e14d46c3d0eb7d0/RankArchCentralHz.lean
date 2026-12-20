import Q484.Height.SchemeFibre
import Q484.Height.ComplexEmbedding
import Q484.Height.WeierstrassAction
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry WeierstrassCurve.Affine
set_option maxHeartbeats 1000000
variable {I K L : Type} [LinearOrder I] [Fintype I] [Field K] [Field L]
    [CharZero L] [Algebra K L] [DecidableEq K] [DecidableEq L] [Algebra L ℂ]
    {G B : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
    {S : PairIndex I → Over (Spec (.of K))} [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]

theorem rankArchCentralHz (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ))
    (f : ∀ j, S j ⟶ B)
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
    (Rstar : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (P : I → W.Point)
    (projStar : (fun k => identify (mapFieldPoints (arrow ≫ Pi.π (fun _ : I => B) k)
      (restrictPoints G (fieldPointArrow K L) Rstar))) =
      fun j => weierstrassBasePoint W L (P j))
    (log : Point (W.baseChange L) → ℂ)
    (law : ∀ a, exp (log a) = complexPointEmbedding W L a)
    {Cplx : PairIndex I → Type} [∀ j, AddCommGroup (Cplx j)]
    (embed : ∀ j, schemePoints (S j) (Over.mk (fieldSpecMap K L)) →+ Cplx j)
    (baseC : ∀ j, Cplx j →+ Point ((W.baseChange L).baseChange ℂ))
    (compat : ∀ j y, baseC j (embed j y) =
      complexPointEmbedding W L (identify (mapFieldPoints (f j) y)))
    (j : PairIndex I) :
    exp (log (weierstrassBasePoint W L (P j.val.1))) =
      baseC j (embed j (mapFieldPoints (v ≫ Pi.π S j)
        (restrictPoints G (fieldPointArrow K L) Rstar))) := by
  rw [law,compat]
  apply congrArg (complexPointEmbedding W L)
  refine (congrFun projStar j.val.1).symm.trans ?_
  apply congrArg identify
  exact ((schemeFibreMap f arrow v sq (restrictPoints G (fieldPointArrow K L) Rstar)).property j).symm

#print axioms rankArchCentralHz
end Q484.Height
