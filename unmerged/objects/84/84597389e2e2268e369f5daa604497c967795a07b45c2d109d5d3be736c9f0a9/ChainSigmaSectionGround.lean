import Q484.SingleCrystal.ChainRootKernelRestrict
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Readout Q484.Mixed Q484.HeightFull
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A] [GrpObj B] [IsCommMonObj B]
local notation "src" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
theorem chainSigmaGroundTower (F : Type) [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L]
    (C : Over (Spec (.of K))) [GrpObj C] [IsCommMonObj C] (x : schemePoints C src) :
    towerPoints K F L C (restrictPoints C (fieldPointArrow K F) x) =
      restrictPoints C (fieldPointArrow K L) x := by
  have h : towerArrow K F L ≫ fieldPointArrow K F = fieldPointArrow K L := by
    apply Over.OverMorphism.ext
    exact Over.w (towerArrow K F L)
  change Additive.ofMul (towerArrow K F L ≫ fieldPointArrow K F ≫ x.toMul) = _
  rw [← Category.assoc,h]
  rfl

theorem chainSigmaSectionGround [GrpObj (schemeTorus K Unit)] [IsCommMonObj (schemeTorus K Unit)]
    (f : A ⟶ B) [IsMonHom f]
    (r : fieldRows B L → fieldRows A L)
    (s : fieldRows B K → fieldRows A K) (hs : ∀ a, mapFieldPoints f (s a) = a)
    (sec : ∀ a, towerPoints K K L A (s a) = r (towerPoints K K L B a)) :
    ∃ s₀ : schemePoints B src → schemePoints A src, (∀ a, markedGroundMap f (s₀ a) = a) ∧
      (∀ a, restrictPoints A (fieldPointArrow K L) (s₀ a) = r (restrictPoints B (fieldPointArrow K L) a)) ∧
      ∀ (F : Type) [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L]
        (t : fieldRows B F → fieldRows A F),
        (∀ a, towerPoints K F L A (t a) = r (towerPoints K F L B a)) →
        ∀ a, restrictPoints A (fieldPointArrow K F) (s₀ a) = t (restrictPoints B (fieldPointArrow K F) a) := by
  choose s₀ h₀ using fun a => (chainGroundBijective A).2 (s (restrictPoints B (fieldPointArrow K K) a))
  have hl (a) : restrictPoints A (fieldPointArrow K L) (s₀ a) = r (restrictPoints B (fieldPointArrow K L) a) := by
    rw [← chainGroundRestrict L A,h₀,sec,chainGroundRestrict]
  refine ⟨s₀,?_,hl,?_⟩
  · intro a
    apply (chainGroundBijective B).1
    rw [markedOrbitNatural,h₀,hs]
  · intro F _ _ _ _ t ht a
    apply towerPoints_injective K F L A
    rw [chainSigmaGroundTower,hl,ht,chainSigmaGroundTower]
#print axioms chainSigmaSectionGround
end Q484.JointCrystal
