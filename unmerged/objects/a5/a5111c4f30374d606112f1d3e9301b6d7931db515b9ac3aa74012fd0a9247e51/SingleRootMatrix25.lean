import Q484.MixedFull.CharacterFrequency

namespace Q484.CompareFull.Split
open Q484.Mixed Q484.Smooth Matrix
variable {N d : ℕ} [NeZero N]
local notation "Y" => Multiplicative (Fin d → ZMod N)
local notation "U" => (Matrix (Fin d) (Fin d) (ZMod N))ˣ

noncomputable def singleRootDual25 (D : U) : Equiv.Perm Y where
  toFun c := Multiplicative.ofAdd (c.toAdd ᵥ* D.val)
  invFun c := Multiplicative.ofAdd (c.toAdd ᵥ* (D⁻¹).val)
  left_inv c := by
    change Multiplicative.ofAdd ((c.toAdd ᵥ* D.val) ᵥ* (D⁻¹).val) = c
    rw [vecMul_vecMul, Units.mul_inv, vecMul_one]
    rfl
  right_inv c := by
    change Multiplicative.ofAdd ((c.toAdd ᵥ* (D⁻¹).val) ᵥ* D.val) = c
    rw [vecMul_vecMul, Units.inv_mul, vecMul_one]
    rfl

theorem singleRootMatrix25 {F : Type} [Field F] (ζ : F) (χ : Y → Y →* Fˣ)
    (hval : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (D : U) (π : Y → Y) (hπ : ∀ y, (π y).toAdd = D.val *ᵥ y.toAdd) (c y : Y) :
    χ c (π y) = χ (singleRootDual25 D c) y := by
  apply Units.ext
  rw [hval,hval,hπ,dotProduct_mulVec]
  rfl

theorem singleRootFrequency25 {α β : Type} (κ : (ZMod N)ˣ) (g D : U) (r : α × β) (c : Y) :
    globalFrequencies κ (↑(g*D)⁻¹) divisionQ r (singleRootDual25 D c) =
      globalFrequencies κ (↑g⁻¹) divisionQ r c := by
  change ((κ : ZMod N) • (c.toAdd ᵥ* D.val)) ᵥ* ((g*D)⁻¹).val =
    ((κ : ZMod N) • c.toAdd) ᵥ* (g⁻¹).val
  rw [← smul_vecMul, vecMul_vecMul, _root_.mul_inv_rev, Units.val_mul, ← Matrix.mul_assoc,
    Units.mul_inv, Matrix.one_mul]

#print axioms singleRootMatrix25
#print axioms singleRootFrequency25
end Q484.CompareFull.Split

