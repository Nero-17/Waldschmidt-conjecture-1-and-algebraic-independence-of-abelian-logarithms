import Q484.Crystal.ExceptionNeroGateRead
import Q484.Crystal.ExceptionNeroFirstFiniteEval
import Q484.Crystal.ExceptionNeroFirstStart

namespace Q484.Crystal.NeroFirstCopy
open Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 750000
variable {I J H L : Type} [Fintype I] [Fintype J] [Fintype H]
    [Field L] [NumberField L] [Algebra L ℂ] {k : ℕ}
    (w : J → Fin k → I × Fin 4) (Φ : J → (Fin k → Fin 2) → L)
    (B : Fin 4 → Matrix (Fin 2) (Fin 2) L) (Y : I → NeroSL L)

noncomputable def firstLiftedRead : (J × (Fin k → Fin 2) → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ j, ∑ a, algebraMap L ℂ (Φ j a) *
    (localTensor w (fun l => (B l.2).map (algebraMap L ℂ) *
      (Y l.1).val.map (algebraMap L ℂ)) j).mulVec (fun b => v (j,b)) a
  map_add' v v' := by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum,
      RingHom.id_apply]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring

theorem firstLiftedRead_cast (v : J × (Fin k → Fin 2) → L) :
    firstLiftedRead w Φ B Y (gateIota L _ v) = algebraMap L ℂ (gateRead w Φ B v Y) := by
  simp only [firstLiftedRead, gateIota, gateRead, LinearMap.coe_mk, AddHom.coe_mk,
    localTensor, Matrix.of_apply, Matrix.mulVec, dotProduct, map_sum, map_mul, map_prod,
    Matrix.mul_apply, Matrix.map_apply]

theorem firstLiftedRead_nonzero (V : H → J × (Fin k → Fin 2) → L)
    (β : H → ℂ) (ind : LinearIndependent L β) (r : H) (hr : gateRead w Φ B (V r) Y ≠ 0) :
    firstLiftedRead w Φ B Y (exceptionNeroWeighted V β) ≠ 0 := by
  have eq : exceptionNeroWeighted V β = ∑ j, β j • gateIota L _ (V j) := by
    funext i
    simp only [exceptionNeroWeighted, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      gateIota, LinearMap.coe_mk, AddHom.coe_mk, mul_comm]
  rw [eq, map_sum]
  simp only [map_smul, firstLiftedRead_cast, smul_eq_mul]
  intro hz
  apply hr
  apply Fintype.linearIndependent_iff.mp ind (fun j => gateRead w Φ B (V j) Y) _ r
  simpa only [Algebra.smul_def, mul_comm] using hz

#print axioms firstLiftedRead_nonzero
end Q484.Crystal.NeroFirstCopy
