import JACMTower

namespace Q484.JACMTower

variable {N : ℕ} {G T : Type*} [AddCommGroup G] [AddCommGroup T]
    [Module (ZMod N) T]

def divisionShift (N : ℕ) {U : Type*} [AddCommGroup U] [Module (ZMod N) U]
    (d : U) : ZMod N →ₗ[ZMod N] U where
  toFun a := a • d
  map_add' a b := add_smul a b d
  map_smul' a b := mul_smul a b d

theorem divisionShift_int (d : T) (a : ℤ) :
    divisionShift N d (a : ZMod N) = a • d := by
  have h := map_zsmul (divisionShift N d) (1 : ZMod N) a
  have h1 : divisionShift N d 1 = d := one_smul (ZMod N) d
  simpa only [zsmul_one, h1] using h

-- The label map identifies its image with the full N-torsion subgroup.
theorem divisionShift_of_points (label : T →+ G)
    (cover : ∀ g : G, N • g = 0 → ∃ d : T, label d = g)
    (P Q : G) (h : N • P = N • Q) :
    ∃ shift : ZMod N →ₗ[ZMod N] T,
      (∀ a : ℤ, label (shift (a : ZMod N)) = a • (P - Q)) ∧
      (∀ a b : ℤ, (a : ZMod N) = (b : ZMod N) →
        a • (P - Q) = b • (P - Q)) ∧
      (∀ a b : ZMod N, shift (a + b) = shift a + shift b) ∧
      (∀ (a : ℤ) (t : T),
        a • Q + label (changeDivision shift ((a : ZMod N), t)).2 =
          a • P + label t) := by
  obtain ⟨d, hd⟩ := cover (P - Q) (by rw [smul_sub, h, sub_self])
  have he (a : ℤ) : label (divisionShift N d (a : ZMod N)) = a • (P - Q) := by
    rw [divisionShift_int, map_zsmul, hd]
  refine ⟨divisionShift N d, he, ?_, fun a b => map_add _ a b, ?_⟩
  · intro a b hab
    rw [← he a, ← he b, hab]
  · intro a t
    change a • Q + label (t + divisionShift N d (a : ZMod N)) = _
    rw [map_add, he, smul_sub]
    abel

end Q484.JACMTower
