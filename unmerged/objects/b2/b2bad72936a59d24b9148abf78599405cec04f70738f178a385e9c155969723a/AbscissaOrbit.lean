import Q484.HeightFull.OrbitShiftPosition
import Q484.Height.PureTorsion
namespace Q484.Height
open Q484.Crystal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I))
local notation "Rows" => (Fin d → ZMod N)
local notation "J" => (I ⊕ (Bool × Fin 2))
local notation "A" => (ZMod N × ZMod N)
variable {B E U : Type} [AddCommGroup B] [AddCommGroup E] [AddCommGroup U]
  (Q : E) (basis : killedBy N E ≃+ TorsionCoords I N)
  (β : killedBy N U ≃+ ZMod N × ZMod N) (b : killedBy N B ≃+ ZMod N × ZMod N)
  (p : E →+ (I → B)) (t : U →+ B)

theorem orbitShiftActual_marked_mul (z : Rows) (i : I) :
    N • orbitShiftActual e Q basis β p t z (.inl i) =
      (z (e.symm .scalar)).val • p (N • Q) i := by
  let a := basis.symm (columnSplit I N (z ∘ e.symm)).1.2
  change (N • p ((z (e.symm .scalar)).val • Q + a.val)) i = _
  rw [← map_nsmul,smul_add,show N • a.val = 0 from a.property,add_zero,
      smul_comm N (z (e.symm .scalar)).val, map_nsmul]
  rfl

theorem orbitShiftActual_pure_mul (z : Rows) (u : Bool × Fin 2) :
    N • orbitShiftActual e Q basis β p t z (.inr u) = 0 := by
  change N • t (orbitPurePoint β (z ∘ e.symm) u.1 u.2) = 0
  rw [← map_nsmul]
  cases u with
  | mk s k =>
    cases s <;> exact (congrArg t (show N • (β.symm _).val = 0 from
      (β.symm _).property)).trans (map_zero t)
end
#print axioms orbitShiftActual_marked_mul
#print axioms orbitShiftActual_pure_mul
end Q484.Height
