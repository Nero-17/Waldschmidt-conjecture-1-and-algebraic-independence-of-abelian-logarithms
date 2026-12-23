import Q484.CrystalFull.Deuring72TraceIrred
import Q484.JointCrystal.Entry75IntegralDisc
import JMapTowerN26orbit

namespace Q484.Crystal

theorem n26IntegralShiftDegree {R : Type*} [Ring R] [CharZero R]
    (dual : R →+ R) (fixInt : ∀ m : ℤ, dual (m : R) = (m : R))
    (deg : R → ℤ) (norm : ∀ f : R, f * dual f = (deg f : R))
    (pos : ∀ f, f ≠ 0 → 0 < deg f)
    (α : R) (ns : ∀ z : ℤ, α ≠ (z : R)) (t : ℤ)
    (traceEq : α + dual α = (t : R)) :
    0 < deg ((2:R) * α - (t:R)) ∧
    deg ((2:R) * α - (t:R)) = 4 * deg α - t^2 ∧
    ∀ (F : Type*) [Field F] [CharZero F] (A : Matrix (Fin 2) (Fin 2) F),
      A.trace = (t:F) → A.det = (deg α : F) →
      (∀ n : ℤ, (A - (n : Matrix (Fin 2) (Fin 2) F)).det = (deg (α - (n:R)) : F) ∧
        (A - (n : Matrix (Fin 2) (Fin 2) F)).det ≠ 0) ∧
      (∀ (K : Type*) [Field K] [CharZero K] [Algebra F K],
        (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det) ∧
      (∀ [IsAlgClosed F],
        {B : Matrix (Fin 2) (Fin 2) F | B.trace = A.trace ∧ B.det = A.det} =
          (fun P : Matrix (Fin 2) (Fin 2) F => P * A * P⁻¹) '' {P | P.det = 1}) := by
  have formula := deuring72_degree dual fixInt deg norm α t traceEq
  have ne := deuring72_nonscalar dual fixInt deg norm α t traceEq pos ns
  refine ⟨pos _ (sub_ne_zero.mpr ne), ?_, ?_⟩
  · have eq := formula 2 (-t)
    rw [Int.cast_ofNat, Int.cast_neg, ← sub_eq_add_neg] at eq
    rw [eq]
    ring
  intro F _ _ A ht hd
  have shifts (n : ℤ) :
      (A - (n : Matrix (Fin 2) (Fin 2) F)).det = (deg (α - (n:R)) : F) ∧
      (A - (n : Matrix (Fin 2) (Fin 2) F)).det ≠ 0 := by
    have eq := formula 1 (-n)
    rw [Int.cast_one, one_mul, Int.cast_neg, ← sub_eq_add_neg] at eq
    have det : (A - (n : Matrix (Fin 2) (Fin 2) F)).det =
        A.det - (n:F) * A.trace + (n:F)^2 := by
      rw [← zsmul_one n, ← Int.cast_smul_eq_zsmul F n]
      simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.one_apply]
      ring
    have value : (A - (n : Matrix (Fin 2) (Fin 2) F)).det = (deg (α - (n:R)) : F) := by
      rw [det, ht, hd, eq]
      push_cast
      ring
    refine ⟨value, ?_⟩
    rw [value]
    exact_mod_cast (pos _ (sub_ne_zero.mpr (ns n))).ne'
  have hp : 0 < deg α := pos _ (by simpa using ns 0)
  have hn : A.det = ((deg α).toNat : F) := by
    rw [hd, ← Int.cast_natCast, Int.toNat_of_nonneg hp.le]
  refine ⟨shifts, ?_, ?_⟩
  · intro K _ _ _
    exact Q484.JointCrystal.entry75IntegralDisc (K := K) A t (deg α).toNat ht hn
      (fun n => (shifts n).2)
  · intro _
    have sep := Q484.JointCrystal.entry75IntegralDisc (K := F) A t (deg α).toNat ht hn
      (fun n => (shifts n).2)
    apply n26Orbit A
    have mapid : A.map (algebraMap F F) = A := by
      ext i j
      rfl
    rw [mapid] at sep
    exact sep

#print axioms n26IntegralShiftDegree
end Q484.Crystal
