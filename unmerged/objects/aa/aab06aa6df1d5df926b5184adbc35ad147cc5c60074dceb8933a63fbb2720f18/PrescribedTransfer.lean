import Q484.HeightFull.PrescribedBasis
import Q484.HeightFull.OrbitCoverCenterLines
import Q484.Height.ColumnGalois

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry Q484.Readout

variable {I K L M : Type} [LinearOrder I] [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [Algebra M L] [IsScalarTower K M L]
    (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

local notation "GP" => schemePoints G (Over.mk (fieldSpecMap K L))
local notation "GM" => schemePoints G (Over.mk (fieldSpecMap K M))
local notation "BP" => schemePoints B (Over.mk (fieldSpecMap K L))
local notation "BM" => schemePoints B (Over.mk (fieldSpecMap K M))

theorem prescribed_tower_point (N : ℕ)
    (onto : Function.Surjective (torsionProjection N (towerPoints K M L G)))
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (Q₀ : GM) (hQ₀ : N • Q₀ = restrictPoints G (fieldPointArrow K M) R)
    (q : GP) (hq : N • q = restrictPoints G (fieldPointArrow K L) R) :
    ∃ Q : GM, N • Q = restrictPoints G (fieldPointArrow K M) R ∧
      towerPoints K M L G Q = q := by
  have hr : towerPoints K M L G (restrictPoints G (fieldPointArrow K M) R) =
      restrictPoints G (fieldPointArrow K L) R := by
    have h : towerArrow K M L ≫ fieldPointArrow K M = fieldPointArrow K L := by
      apply Over.OverMorphism.ext
      exact Over.w (towerArrow K M L)
    change Additive.ofMul (towerArrow K M L ≫ fieldPointArrow K M ≫ R.toMul) =
      Additive.ofMul (fieldPointArrow K L ≫ R.toMul)
    rw [← Category.assoc,h]
  have hd : N • (q - towerPoints K M L G Q₀) = 0 := by
    rw [smul_sub,hq,← map_nsmul,hQ₀,hr,sub_self]
  obtain ⟨z,hz⟩ := onto ⟨_,hd⟩
  refine ⟨z.val + Q₀,?_,?_⟩
  · rw [smul_add,show N • z.val = 0 from z.property,zero_add,hQ₀]
  · rw [map_add,show towerPoints K M L G z.val = q - towerPoints K M L G Q₀ from
      congrArg Subtype.val hz,sub_add_cancel]

theorem prescribed_transfer {A : Type} [AddCommGroup A] (N : ℕ)
    (ontoG : Function.Surjective (torsionProjection N (towerPoints K M L G)))
    (ontoB : Function.Surjective (torsionProjection N (towerPoints K M L B)))
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (Q₀ : GM) (hQ₀ : N • Q₀ = restrictPoints G (fieldPointArrow K M) R)
    (q : GP) (hq : N • q = restrictPoints G (fieldPointArrow K L) R)
    (βL : killedBy N BP ≃+ ZMod N × ZMod N)
    (basisL : killedBy N GP ≃+ TorsionCoords I N)
    (i : (PairIndex I → Additive Lˣ) →+ GP) (π : GP →+ (I → A))
    (betti : killedBy N A ≃+ ZMod N × ZMod N)
    (ζ : killedBy N (Additive Lˣ) ≃+ ZMod N)
    (hb : ∀ z, (basisL z).1 = coordinateKilledBy N I betti (torsionProjection N π z))
    (ht : ∀ w, basisL (torsionProjection N i w) = (0,coordinateKilledBy N (PairIndex I) ζ w)) :
    ∃ (Q : GM) (β : killedBy N BM ≃+ ZMod N × ZMod N)
      (basis : killedBy N GM ≃+ TorsionCoords I N),
      N • Q = restrictPoints G (fieldPointArrow K M) R ∧
      towerPoints K M L G Q = q ∧
      (∀ z, β z = βL (torsionProjection N (towerPoints K M L B) z)) ∧
      (∀ z, basis z = basisL (torsionProjection N (towerPoints K M L G) z)) ∧
      (∀ z, (basis z).1 = coordinateKilledBy N I betti
        (torsionProjection N π (torsionProjection N (towerPoints K M L G) z))) ∧
      (∀ z w, torsionProjection N (towerPoints K M L G) z = torsionProjection N i w →
        (basis z).2 = coordinateKilledBy N (PairIndex I) ζ w) := by
  obtain ⟨Q,hQ,hq'⟩ := prescribed_tower_point G N ontoG R Q₀ hQ₀ q hq
  have hg : Function.Bijective (torsionProjection N (towerPoints K M L G)) :=
    ⟨fun _ _ h => Subtype.ext (towerPoints_injective K M L G (congrArg Subtype.val h)),ontoG⟩
  have hb' : Function.Bijective (torsionProjection N (towerPoints K M L B)) :=
    ⟨fun _ _ h => Subtype.ext (towerPoints_injective K M L B (congrArg Subtype.val h)),ontoB⟩
  exact ⟨Q,(AddEquiv.ofBijective _ hb').trans βL,(AddEquiv.ofBijective _ hg).trans basisL,
    hQ,hq',fun _ => rfl,fun _ => rfl,
    prescribed_basis_descent N _ hg i π _ _ basisL hb ht⟩

#print axioms prescribed_transfer
end Q484.Height
