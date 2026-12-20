import Q484.HeightFull.ActionRankGeneric
import Q484.HeightFull.ActionRankMap
import Q484.HeightFull.ActionRankDomain
import Q484.HeightFull.ActionRankFamilyFinite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open Q484.Height Q484.Geometry Q484.Readout Q484.Division Q484.Height.IntegralTorus Filter
open Q484.Projection.ProjectiveChart IsLocalRing
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

variable {I K L A : Type} [LinearOrder I] [Fintype I] [Field K] [NumberField K]
  [Field L] [Algebra K L] [AddCommGroup A] [Algebra K ℂ]
  {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
  {C : AbelianVariety K} {S : PairIndex I → Over (Spec (.of K))}
local notation "B" => C.variety


open Q484.JointCrystal
theorem actionRankPresentation
    (f : ∀ j, S j ⟶ B)
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => B) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    [GrpObj (∏ᶜ fun _ : I => B)] [∀ s, IsMonHom (Pi.π (fun _ : I => B) s)]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    {e : C.variety.left ⟶ space (Fin 3) K} {r : PairIndex I → fieldRows B ℂ}
    (models : ∀ j, ActionMilneModel (C := C) (f j) e (r j))
    (hc : ∀ j, QuasiCompact (f j).left) (hs : ∀ j, IsSeparated (f j).left)
    (ht : ∀ j, LocallyOfFiniteType (f j).left) :
    IsMonHom arrow ∧ IsSeparated G.hom ∧ LocallyOfFiniteType G.hom ∧
    QuasiCompact G.hom ∧ LocallyOfFinitePresentation G.hom ∧ QuasiSeparated G.hom ∧
    ∃ c : schemeTorus K (PairIndex I) ⟶ G, IsPullback c (lineBase _) arrow 1 ∧
      (∀ j, c ≫ v ≫ Pi.π S j = torusProjection K (PairIndex I) j ≫ (models j).inc) ∧
      ∃ (n : ℕ) (U : Fin n → (∏ᶜ (fun _ : I => B)).left.Opens),
        (∀ y, ∃ i, y ∈ U i) ∧
        (∀ i, QuasiCompact ((U i).ι ≫ (∏ᶜ fun _ : I => B).hom) ∧
          LocallyOfFinitePresentation ((U i).ι ≫ (∏ᶜ fun _ : I => B).hom) ∧
          QuasiSeparated ((U i).ι ≫ (∏ᶜ fun _ : I => B).hom)) ∧
        ∀ i, ∃ s : (U i).toScheme ⟶ G.left, s ≫ arrow.left = (U i).ι := by
  obtain ⟨qc,sep,ft⟩ := actionRankFamilyFinite f arrow v sq hc hs ht
  obtain ⟨_,fp,qs,c,ker,comp,n,U,cover,sections⟩ := actionRankGeneric f arrow v sq models
  exact ⟨actionRankMap arrow,sep,ft,qc,fp,qs,c,ker,comp,n,U,cover,
    fun i => actionRankDomain I C (U i),sections⟩
#print axioms actionRankPresentation
end Q484.HeightFull
