import JLTorKernel
import JTorJoin
namespace Q484.Local
variable {Idx : Type*} (G : Idx → Type*) [∀ j, Group (G j)]
def fw_factor_projection (i : Idx) : (∀ j, G j) →* G i where
  toFun x := x i
  map_one' := rfl
  map_mul' _ _ := rfl
theorem fw_factor_projection_surjective (i : Idx) : Function.Surjective (fw_factor_projection G i) := by
  classical
  intro y
  refine ⟨Function.update (fun j => (1 : G j)) i y, ?_⟩
  change Function.update (fun j => (1 : G j)) i y i = y
  simp
theorem fw_factor_projection_preimage_ncard [Finite Idx] [∀ j, Finite (G j)] (i : Idx) (B : Set (G i)) :
    (fw_factor_projection G i ⁻¹' B).ncard = B.ncard * Nat.card (fw_factor_projection G i).ker := by
  classical
  letI := Fintype.ofFinite Idx
  letI : ∀ j, Fintype (G j) := fun j => Fintype.ofFinite (G j)
  exact fw_preimage_ncard_of_surjective (fw_factor_projection G i) (fw_factor_projection_surjective G i) B
end Q484.Local
