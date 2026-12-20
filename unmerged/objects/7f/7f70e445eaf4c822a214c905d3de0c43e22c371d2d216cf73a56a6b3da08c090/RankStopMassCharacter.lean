import Q484.Height.VectorTorsion
import Q484.MixedFull.Character

namespace Q484.CompareFull.Split
open Q484.Height Q484.Mixed Matrix
variable {F : Type} [Field F] {N : ℕ} [NeZero N]
    (root : ZMod N ≃+ killedBy N (Additive Fˣ))
noncomputable def rankStopMassZeta : F := (root 1).val.toMul

variable (d : ℕ)
local notation "G" => Multiplicative (Fin d → ZMod N)
noncomputable def rankStopMassCharacter (x : G) : G →* Fˣ where
  toFun y := (root (dotProduct x.toAdd y.toAdd)).val.toMul
  map_one' := by
    change (root (dotProduct x.toAdd 0)).val.toMul = 1
    rw [dotProduct_zero, map_zero]
    rfl
  map_mul' y z := by
    change (root (dotProduct x.toAdd (y.toAdd + z.toAdd))).val.toMul = _
    rw [dotProduct_add,map_add]
    rfl

theorem rankStopMassCharacter_spec [CharZero F] (τ : F →ₐ[ℚ] ℂ)
    (he : τ ((root 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / N)) :
    Function.Injective (rankStopMassCharacter root d) ∧
    (∀ x y, (rankStopMassCharacter root d x y : F) =
      rankStopMassZeta root ^ (dotProduct x.toAdd y.toAdd).val) ∧
    τ (rankStopMassZeta root) = ZMod.stdAddChar (1 : ZMod N) ∧
    rankStopMassZeta root ^ N = 1 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y h
    apply Multiplicative.toAdd.injective
    funext i
    have e : dotProduct x.toAdd (Pi.single i 1) = dotProduct y.toAdd (Pi.single i 1) := by
      apply root.injective
      apply Subtype.ext
      exact DFunLike.congr_fun h (Multiplicative.ofAdd (Pi.single i 1))
    simpa [dotProduct, Pi.single_apply] using e
  · intro x y
    let a := dotProduct x.toAdd y.toAdd
    have ha : root a = a.val • root 1 := by rw [← map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
    change ((root a).val.toMul : F) = _
    rw [ha]
    exact Units.val_pow_eq_pow_val _ _
  · exact he.trans (divisionRoot_exp (N:=N) (RingHom.id ℂ) (ZMod.stdAddChar (1 : ZMod N)) rfl).symm
  · apply τ.injective
    rw [map_pow,map_one]
    unfold rankStopMassZeta
    change τ ((root 1).val.toMul : F) ^ N = 1
    rw [he]
    exact (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).pow_eq_one
#print axioms rankStopMassCharacter_spec
end Q484.CompareFull.Split
