import Q484.SignedFull.KatoInitialCross39

namespace Q484.Signed
open PowerSeries Matrix
open scoped Matrix
variable {L : Type*} [Field L]

theorem katoCrossBasis40 (M : Matrix (Fin 2) (Fin 2) L) (hm : M.det ≠ 0)
    (x y : Fin 2 → L) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    ((a • (M *ᵥ x)) 0 * (b • (M *ᵥ y)) 1 ≠
      (a • (M *ᵥ x)) 1 * (b • (M *ᵥ y)) 0) ↔ x 0 * y 1 ≠ x 1 * y 0 := by
  have eq : (a • (M *ᵥ x)) 0 * (b • (M *ᵥ y)) 1 -
      (a • (M *ᵥ x)) 1 * (b • (M *ᵥ y)) 0 =
      (a * b * M.det) * (x 0 * y 1 - x 1 * y 0) := by
    simp only [Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,Fin.sum_univ_two,det_fin_two]
    ring
  rw [← sub_ne_zero,eq,mul_ne_zero_iff, and_iff_right (mul_ne_zero (mul_ne_zero ha hb) hm),
    sub_ne_zero]

theorem katoArithmeticBasis40 (ρ : Fin 2 → L) (Y Z : Fin 2 → PowerSeries L)
    (B : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    {h g : PowerSeries L} (hh : h ≠ 0) (fraction : ∀ i, Y i * h = Z i * g)
    (r : ℕ) (low : ∀ k < r, signedRowCoeff k Y = 0)
    (M : Matrix (Fin 2) (Fin 2) L) (hm : M.det ≠ 0)
    (x : Fin 2 → L) (y : Fin 2 → Fin 2 → L)
    (a : L) (b : Fin 2 → L) (ha : a ≠ 0) (hb : ∀ i, b i ≠ 0)
    (lead : ∀ j, signedRowCoeff r Y 0 + ρ j * signedRowCoeff r Y 1 = (a • (M *ᵥ x)) j)
    (rows : ∀ i j, constantCoeff (B i j) = (b i • (M *ᵥ y i)) j)
    (sep : ∀ i, x 0 * y i 1 ≠ x 1 * y i 0) :
    ∀ i, acRootSeries ρ Z 0 * B i 1 ≠ acRootSeries ρ Z 1 * B i 0 := by
  have cross (i : Fin 2) :
      (signedRowCoeff r Y 0 + ρ 0 * signedRowCoeff r Y 1) * constantCoeff (B i 1) ≠
      (signedRowCoeff r Y 0 + ρ 1 * signedRowCoeff r Y 1) * constantCoeff (B i 0) := by
    rw [lead,lead,rows,rows]
    exact (katoCrossBasis40 M hm x (y i) ha (hb i)).mpr (sep i)
  have ac : signedRowCoeff r Y ≠ 0 := by
    intro he
    exact cross 0 (by simp [he])
  exact katoArithmeticCross39 ρ Y Z B hh fraction r low ac cross

#print axioms katoArithmeticBasis40
end Q484.Signed
