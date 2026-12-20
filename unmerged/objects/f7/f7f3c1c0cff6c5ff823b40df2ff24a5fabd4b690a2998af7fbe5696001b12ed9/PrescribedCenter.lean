import Q484.HeightFull.PrescribedTransfer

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

theorem prescribed_center_transfer {A : Type} [AddCommGroup A] (N : ℕ)
    (ontoG : Function.Surjective (torsionProjection N (towerPoints K M L G)))
    (ontoB : Function.Surjective (torsionProjection N (towerPoints K M L B)))
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (Q₀ : GM) (hQ₀ : N • Q₀ = restrictPoints G (fieldPointArrow K M) R)
    (q : GP) (hq : N • q = restrictPoints G (fieldPointArrow K L) R)
    {H : PairIndex I → Type} [∀ j, AddCommGroup (H j)]
    (p : ∀ j, H j →+ BP) (e : GP ≃+ fibreGroup p)
    (identify : BP ≃+ A) (betti : killedBy N A ≃+ ZMod N × ZMod N)
    (ζ : killedBy N (Additive Lˣ) ≃+ ZMod N)
    (inc : ∀ j, Additive Lˣ →+ H j)
    (hex : ∀ j y, identify (p j y) = 0 ↔ ∃ z, inc j z = y)
    (line : ∀ j, ((ZMod N × ZMod N) × ZMod N) ≃+ killedBy N (H j))
    (hline : ∀ j m, (line j (0,m)).val = inc j (ζ.symm m).val)
    (basisL : killedBy N GP ≃+ TorsionCoords I N)
    (row : ∀ x i, (e (basisL.symm x).val).val.1 i =
      (((centerRestrict N identify).trans betti).symm (x.1 i)).val)
    (col : ∀ x j, (e (basisL.symm x).val).val.2 j = (line j (x.1 j.val.1,x.2 j)).val) :
    let βL := (centerRestrict N identify).trans betti
    let f := fun j => identify.toAddMonoidHom.comp (p j)
    let φ := e.trans (fibreChange identify p)
    let i := realizedInjection f inc hex φ
    let π := realizedProjection f φ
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
  intro βL f φ i π
  obtain ⟨hb,ht⟩ := prescribed_product_compatible p e N identify βL betti ζ inc hex
    line hline (fun x => identify.apply_symm_apply (betti.symm x).val) basisL row col
  exact prescribed_transfer G B N ontoG ontoB R Q₀ hQ₀ q hq βL basisL i π betti ζ hb ht

#print axioms prescribed_center_transfer
end Q484.Height

