import Q484.Crystal.LocalSolve23
import Q484.Crystal.PairRealCupLocal23

namespace Q484.Crystal
open NeroFirstCopy Q484.CrystalFull Q484.JointCrystal Q484.MixedSlots Q484.Height

theorem pairRealCupSmall23 {F K D : Type} [Field F] [NumberField F]
    [NormedField K] [CharZero K] [Algebra F K] [Ring D] [Algebra ℚ D]
    (ρ : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) K) (ζ j : D)
    (U : Matrix (Fin 2) (Fin 2) K)
    (V : Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (A : Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (hA : ∀ l, (A l).det = 1)
    (natural : ∀ l, V l * ((firstQuotientScale l : F) • A l).map (algebraMap F K) =
      ρ (firstQuotientArrow (2*ζ+1) j l) * U)
    (hU : ∀ r c, U r c ∈ fixedUniqueClosure (algebraMap F K))
    (hρ : ∀ l r c, ρ (firstQuotientArrow (2*ζ+1) j l) r c ∈
      fixedUniqueClosure (algebraMap F K)) :
    ∀ l r c, V l r c ∈ fixedUniqueClosure (algebraMap F K) := by
  intro l r c
  let S := fixedUniqueClosure (algebraMap F K)
  let Q := ((firstQuotientScale l : F) • A l).map (algebraMap F K)
  refine localSolve23 S Q.transpose (V l r) ?_ ?_ ?_ c
  · have hn : (firstQuotientScale l : F) ≠ 0 := by
      apply Nat.cast_ne_zero.mpr
      fin_cases l <;> decide
    rw [Matrix.det_transpose]
    unfold Q
    have hd : (((firstQuotientScale l : F) • A l).map (algebraMap F K)).det =
        algebraMap F K (((firstQuotientScale l : F) • A l).det) :=
      ((algebraMap F K).map_det ((firstQuotientScale l : F) • A l)).symm
    rw [hd, Matrix.det_smul, hA, mul_one]
    exact (map_ne_zero (algebraMap F K)).mpr (pow_ne_zero _ hn)
  · intro i t
    change algebraMap F K (((firstQuotientScale l : F) • A l) t i) ∈
      closure (Set.range (algebraMap F K))
    exact subset_closure ⟨_, rfl⟩
  · intro i
    have h : Q.transpose.mulVec (V l r) i = (V l * Q) r i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply,
        Fin.sum_univ_two, mul_comm]
    rw [h]
    unfold Q
    rw [natural, Matrix.mul_apply, Fin.sum_univ_two]
    exact S.add_mem (S.mul_mem (hρ l r 0) (hU 0 i)) (S.mul_mem (hρ l r 1) (hU 1 i))

#print axioms pairRealCupSmall23
end Q484.Crystal
