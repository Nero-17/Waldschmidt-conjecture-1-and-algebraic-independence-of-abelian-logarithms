import Q484.HeightFull.MarkedProjectionData
import Q484.HeightComplex.PoleOrbit
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.HeightFull
open Q484.Crystal MarkedProjection
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

theorem gridGoodOfSafe {J B U : Type} [AddCommGroup B] [AddCommGroup U]
    {M : J → Type} (emb : B →+ U) (pts : J → B) (D : ∀ i, M i → B)
    (safe : ∀ i, emb (pts i) ≠ 0 ∧ ∀ j,
      emb (pts i + D i j) ≠ 0 ∧ emb (pts i - D i j) ≠ 0) :
    Good pts D := by
  intro i
  refine ⟨fun h => (safe i).1 (by rw [h,map_zero]),?_⟩
  intro j
  exact ⟨fun h => ((safe i).2 j).2 (by rw [h,sub_self,map_zero]),
    fun h => ((safe i).2 j).1 (by rw [h,neg_add_cancel,map_zero])⟩

variable {L F I : Type} [Field L] [Field F] [Algebra L F] [DecidableEq F]
  [LinearOrder I] {J : I → Type}
  {G B : Over (Spec (.of L))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
local notation "Src" => schemePoints G (Over.mk (fieldSpecMap L F))
local notation "Tgt" => schemePoints B (Over.mk (fieldSpecMap L F))
local notation "Idx" => I ⊕ (Bool × Fin 2)

theorem schemeGridOrbitGood (datum : MarkedProjectionData G B F J)
    {N d : ℕ} [NeZero N] (Q : Src) (basis : killedBy N Src ≃+ TorsionCoords I N)
    (β : killedBy N Tgt ≃+ ZMod N × ZMod N) (e : Fin d ≃ Col I (PairIndex I))
    (vec : ZMod N → Src → (Bool → Fin 2 → Tgt) → Idx → F)
    (tor : ZMod N → Src → (Bool → Fin 2 → Tgt) → ∀ i, Labels J i → F)
    {U : Type} [AddCommGroup U] (emb : Tgt →+ U) (y : Fin d → ZMod N) :
    let rows := hpOrbitInput Q basis β e
    let row := rows (Multiplicative.ofAdd y)
    let pts := combined (datum.base row.2.1) row.2.2
    let D := marks datum.marks
    let coords := gridPhysicalFamily datum.curve datum.base datum.marks datum.affine ZMod.val N vec tor
    let values := coords row.1 row.2.1 row.2.2
    let pointGrid := orbitProjectiveGrid Q basis β e 1 (projection datum.base datum.marks coords)
    (∀ i, emb (pts i) ≠ 0 ∧ ∀ j, emb (pts i + D i j) ≠ 0 ∧ emb (pts i - D i j) ≠ 0) →
    Good pts D ∧ pointGrid (Multiplicative.ofAdd y) = point True values ∧
      ∀ j, ratio (pointGrid (Multiplicative.ofAdd y)) j = ratio (point True values) j := by
  intro rows row pts D coords values pointGrid safe
  have good := gridGoodOfSafe emb pts D safe
  have eq : pointGrid (Multiplicative.ofAdd y) = point True values := by
    change orbitProjectiveGrid Q basis β e 1 (projection datum.base datum.marks coords)
      (Multiplicative.ofAdd y) = _
    dsimp only [orbitProjectiveGrid]
    rw [one_zsmul]
    change point (Good pts D) values = _
    rw [propext (iff_true_intro good)]
  exact ⟨good,eq,fun j => by rw [eq]⟩
#print axioms schemeGridOrbitGood
end Q484.Height
