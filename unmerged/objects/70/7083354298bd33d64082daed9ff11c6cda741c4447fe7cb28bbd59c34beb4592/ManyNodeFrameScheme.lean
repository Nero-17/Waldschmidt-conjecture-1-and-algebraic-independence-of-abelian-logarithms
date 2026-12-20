import Q484.JointCrystal.ManyNodeFramePhysical
import Q484.HeightFull.GridSchemeValues
import Q484.HeightFull.MarkedCoordinateData
namespace Q484.JointCrystal
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.Mixed Q484.Height Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.FourierCut Q484.Crystal Q484.Upper
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    {I : Type} [LinearOrder I] {n N : ℕ} [NeZero N]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {G₀ B₀ : Over (Spec (.of K))} [GrpObj G₀] [IsCommMonObj G₀] [GrpObj B₀] [IsCommMonObj B₀]
    (datum : MarkedProjectionData G₀ B₀ L (upperMarks (I := I)))
local notation "U" => schemePoints G₀ (Over.mk (fieldSpecMap K L))
local notation "H" => schemePoints B₀ (Over.mk (fieldSpecMap K L))
local notation "Idx" => (I ⊕ (Bool × Fin 2))
local notation "Lab" => Labels (upperMarks (I := I))
local notation "G" => Multiplicative (Fin n → ZMod N)

theorem manyNodeFrameScheme (E : EllipticChart Lab)
    (f : Col I (PairIndex I) ≃ Fin n) (Z : FrameForms Lab n)
    (q : U) (basis : killedBy N U ≃+ TorsionCoords I N)
    (β : killedBy N H ≃+ ZMod N × ZMod N)
    (vec : ZMod N → U → (Bool → Fin 2 → H) → Idx → L)
    (tor : ZMod N → U → (Bool → Fin 2 → H) → ∀ i, Lab i → L)
    (hvec : datum.VectorData vec) (htor : datum.TorusData tor)
    (p : U) (div : N • q = p) (fixed : ∀ g : L ≃ₐ[K] L, g • p = p) :
    let rows := hpOrbitInput q basis β f.symm
    let pts := fun y => combined (datum.base (rows y).2.1) (rows y).2.2
    let ok := fun y => Good (pts y) (MarkedProjection.marks datum.marks)
    let val := fun y => gridPhysicalFamily datum.curve datum.base datum.marks datum.affine
      ZMod.val N vec tor (rows y).1 (rows y).2.1 (rows y).2.2
    (∀ y, ok y → GridValues (algebraMap L ℂ) (val y) Z E
      (fun j => (gridPoint (residuePoint y.toAdd) j : ℂ))) →
    ∀ g : L ≃ₐ[K] L,
    let act := columnProduct (columnLinear N p q div fixed basis) (pureRepresentation N β)
    let M := curveBoxMatrix f.symm act g
    let perm := (curveBoxTransport M.val M.isUnit).toEquiv
    ∀ x, ok (.ofAdd x) → GridValues ((algebraMap L ℂ).comp g.toRingEquiv.toRingHom)
      (val (.ofAdd x)) Z E (fun j => (gridPoint (torsionEquiv n N (perm x)) j : ℂ)) := by
  intro rows pts ok val hval g
  exact manyNodeFramePhysical p q div fixed basis β f.symm datum.curve (algebraMap L ℂ) g
    datum.base datum.marks datum.affine vec tor datum.base_map datum.marks_map datum.affine_map
    (datum.vector_map vec hvec) (datum.torus_map tor htor) Z E (fun x => hval (.ofAdd x))

#print axioms manyNodeFrameScheme
end Q484.JointCrystal
