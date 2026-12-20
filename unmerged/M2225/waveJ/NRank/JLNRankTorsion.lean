import JNRankKill

namespace Q484.Main
open Q484.Geometry Q484.Rank CategoryTheory
open scoped CategoryTheory.MonObj

/-- A single multiplier identifies the two tuples before applying any
local logarithm.  Their logarithm matrices have the same rank at every place. -/
theorem rationalTupleTorsionRank (A : AbelianVariety ℚ) [Module.Finite ℤ A.points]
    {J : Type} [Fintype J] (x y : J → A.points)
    (h : ∀ j, ∃ n : ℕ, 0 < n ∧ n • (x j - y j) = 0) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, m • x j = m • y j) ∧
      ∀ (L : Type) [Field L] [CharZero L] (d : ℕ)
        (log : A.points →+ (Fin d → L)),
        (Matrix.of (fun i j => log (x j) i)).rank =
          (Matrix.of (fun i j => log (y j) i)).rank := by
  classical
  obtain ⟨m, hm, kill⟩ := mordellWeilUniformKillJ A
  have he : ∀ j, m • x j = m • y j := by
    intro j
    have hz := kill _ (h j)
    rwa [smul_sub, sub_eq_zero] at hz
  refine ⟨m, hm, he, ?_⟩
  intro L _ _ d log
  have hmL : (m : L) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have eq : Matrix.of (fun i j => log (x j) i) =
      Matrix.of (fun i j => log (y j) i) := by
    ext i j
    change log (x j) i = log (y j) i
    have e := congrArg log (he j)
    rw [map_nsmul, map_nsmul] at e
    apply mul_left_cancel₀ hmL
    simpa only [Pi.smul_apply, nsmul_eq_mul] using congrFun e i
  rw [eq]

end Q484.Main
