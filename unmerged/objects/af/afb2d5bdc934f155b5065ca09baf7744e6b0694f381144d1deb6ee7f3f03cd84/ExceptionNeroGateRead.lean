import Q484.Crystal.ExceptionNeroFirstArrow
import Q484.Crystal.ExceptionNeroGateTable
import Q484.Crystal.ExceptionNeroGateLift
namespace Q484.Crystal.NeroFirstCopy
noncomputable section
open scoped Classical
variable {I J L : Type} [Field L] [Fintype I] [Fintype J] {k : ℕ}
    (w : J → Fin k → I × Fin 4) (Φ : J → (Fin k → Fin 2) → L)
    (B : Fin 4 → Matrix (Fin 2) (Fin 2) L)

def gateRead : (J × (Fin k → Fin 2) → L) →ₗ[L] ((I → NeroSL L) → L) where
  toFun x g := ∑ j, ∑ a, Φ j a * (localTensor w (fun l => B l.2 * (g l.1).val) j).mulVec
    (fun b => x (j,b)) a
  map_add' x y := by
    funext g
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext g
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum,
      RingHom.id_apply]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring

theorem gateRead_shift (u : I → NeroSL L) (x : J × (Fin k → Fin 2) → L) :
    gateRead w Φ B (firstAct w (fun i => (u i).val) x) =
      neroRightTranslate u (gateRead w Φ B x) := by
  funext g
  simp only [gateRead, LinearMap.coe_mk, AddHom.coe_mk, neroRightTranslate, firstAct]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  change Φ j a * (localTensor w (fun l => B l.2 * (g l.1).val) j).mulVec
    ((localTensor w (fun l => (u l.1).val) j).mulVec (fun b => x (j,b))) a = _
  rw [Matrix.mulVec_mulVec, ← localTensor_mul]
  simp only [Matrix.mul_assoc]

theorem gateRead_table [DecidableEq J] (M : I → ℕ) (F : (I → NeroSL L) → L)
    (safe : ∀ i, gateRead w Φ B (Pi.single i 1) ∈ neroGateSpan M F)
    (cover : ∀ P ∈ neroEvenProducts L M, F * P ∈ LinearMap.range (gateRead w Φ B)) :
    ∃ (D : Type) (_ : Fintype D) (V : D → J × (Fin k → Fin 2) → L),
      (∃ j, gateRead w Φ B (V j) = F) ∧
      (∀ j, ∃ P, gateRead w Φ B (V j) = F * P) ∧
      ∀ W : Submodule L (J × (Fin k → Fin 2) → L), (∀ j, V j ∈ W) →
        (∀ g : I → NeroSL L, ∀ x, x ∈ W → firstAct w (fun i => (g i).val) x ∈ W) →
        ∀ i, Pi.single i 1 ∈ W := by
  have base : ∃ x, gateRead w Φ B x = F := by
    change F ∈ LinearMap.range (gateRead w Φ B)
    simpa only [mul_one] using cover 1 (exceptionNeroGateUnit M)
  have aux (D : Type) [Fintype D] [DecidableEq D] (T : (D → L) →ₗ[L] ((I → NeroSL L) → L))
      (act : (I → NeroSL L) → (D → L) → (D → L))
      (equiv : ∀ g x, T (act g x) = neroRightTranslate g (T x))
      (hs : ∀ i, T (Pi.single i 1) ∈ neroGateSpan M F)
      (hc : ∀ P ∈ neroEvenProducts L M, F * P ∈ LinearMap.range T)
      (hb : ∃ x, T x = F) :
      ∃ (E : Type) (_ : Fintype E) (V : E → D → L),
        (∃ j, T (V j) = F) ∧ (∀ j, ∃ P, T (V j) = F * P) ∧
        ∀ W : Submodule L (D → L), (∀ j, V j ∈ W) →
          (∀ g x, x ∈ W → act g x ∈ W) → ∀ i, Pi.single i 1 ∈ W := by
    have h := exceptionNeroGateTable M F T act equiv
    have eq : (fun a b : D => Classical.propDecidable (a=b)) = (inferInstance : DecidableEq D) :=
      Subsingleton.elim _ _
    rw [eq] at h
    exact h hs hc hb
  exact aux _ (gateRead w Φ B) (fun g => firstAct w (fun i => (g i).val))
    (gateRead_shift w Φ B) safe cover base
#print axioms gateRead_shift
#print axioms gateRead_table
end
end Q484.Crystal.NeroFirstCopy
