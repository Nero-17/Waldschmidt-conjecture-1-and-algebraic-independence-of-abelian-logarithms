import JPackSevenBaseChart
open Q484.Main Q484.Geometry
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    (M : IntermediateField ℚ_[p] L)

def n7_integer_ring : Subring M :=
  (valuationSubring p L).comap M.val.toRingHom

theorem n7_integer_mem (b : M) : b ∈ n7_integer_ring M ↔ ‖(b : L)‖ ≤ 1 := by
  rfl

def n7_integer_map : n7_integer_ring M →+* valuationSubring p L where
  toFun b := ⟨((b : M) : L), b.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem n7_integer_small (π : n7_integer_ring M) (hi : Irreducible π) :
    (n7_integer_map M π : L) ≠ 0 ∧ ‖(n7_integer_map M π : L)‖ < 1 := by
  have hπ : (π : M) ≠ 0 := fun h => hi.ne_zero (Subtype.ext h)
  refine ⟨fun h => hπ (Subtype.ext h), ?_⟩
  change ‖((π : M) : L)‖ < 1
  refine lt_of_le_of_ne ((n7_integer_mem M _).mp π.property) ?_
  intro h
  have hinv : (π : M)⁻¹ ∈ n7_integer_ring M := by
    apply (n7_integer_mem M _).mpr
    change ‖((π : M) : L)⁻¹‖ ≤ 1
    rw [norm_inv,h,inv_one]
  let b : n7_integer_ring M := ⟨(π : M)⁻¹,hinv⟩
  exact hi.not_isUnit ⟨⟨π,b,Subtype.ext (mul_inv_cancel₀ hπ),
    Subtype.ext (inv_mul_cancel₀ hπ)⟩,rfl⟩

end
end Q484.PackSeven
