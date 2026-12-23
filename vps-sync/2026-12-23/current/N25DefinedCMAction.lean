import Q484.Katz.Entry77CMBetti
import Q484.Katz.Entry77CMImage

namespace Q484.Katz
open Q484.Height Q484.JointCrystal WeierstrassCurve.Affine
attribute [local instance] primeFact weierstrassAction

private theorem n25ScalarDescent (A : Mat2 ℤ)
    (ns : ∀ z : ℤ, A ≠ z • (1 : Mat2 ℤ))
    (F : Type) [Field F] [CharZero F] (t : F) :
    (Int.castRingHom F).mapMatrix A ≠ t • (1 : Mat2 F) := by
  intro he
  have diag : (A 0 0 : F) = t := by
    simpa using congrArg (fun B : Mat2 F => B 0 0) he
  apply ns (A 0 0)
  apply Matrix.ext
  intro i j
  apply Int.cast_injective (α := F)
  have entry := congrArg (fun B : Mat2 F => B i j) he
  by_cases h : i = j <;> simpa [Matrix.one_apply,h,← diag] using entry

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    {W₀ : WeierstrassCurve.Affine K}

private theorem n25IntegralCommutation (d : CurveBetti W₀ L) (A : Mat2 ℤ)
    (f : AddMonoid.End (Point (W₀.baseChange L)))
    (defined : ∀ (g : L ≃ₐ[K] L) x, f (g • x) = g • f x)
    (rep : ∀ N (hn : N ≠ 0) v, ((d.basis N hn).symm (entry77Action A N v)).val =
      f ((d.basis N hn).symm v).val)
    (p : Nat.Primes) (g : L ≃ₐ[K] L) :
    (Int.castRingHom ℤ_[p.val]).mapMatrix A * d.tateMatrix g p =
      d.tateMatrix g p * (Int.castRingHom ℤ_[p.val]).mapMatrix A := by
  apply Matrix.ext
  intro i j
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  have hn : p.val ^ n ≠ 0 := pow_ne_zero n p.property.ne_zero
  have finite := entry77_finite_cm d A f defined (p.val^n) hn (rep _ hn) g
  have reduce : (PadicInt.toZModPow (p := p.val) n).mapMatrix
      ((Int.castRingHom ℤ_[p.val]).mapMatrix A) =
      (Int.castRingHom (ZMod (p.val^n))).mapMatrix A := by
    ext
    simp
  rw [← reduce,← d.tateSpec,← map_mul,← map_mul] at finite
  exact congrArg (fun B : Mat2 (ZMod (p.val^n)) => B i j) finite

/-- The entire family comes from one integral action on the reference
period lattice, on the field where the given endomorphism is defined. -/
theorem n25DefinedCMAction (d : CurveBetti W₀ L)
    (f : AddMonoid.End (Point (W₀.baseChange L))) (ns : ∀ n : ℤ, ¬ ∀ x, f x = n • x)
    (a : ℂ) (acts : ∀ x z, complexPointEmbedding W₀ L x = d.exp z →
      complexPointEmbedding W₀ L (f x) = d.exp (a*z))
    (defined : ∀ (g : L ≃ₐ[K] L) x, f (g • x) = g • f x) :
    ∃ A : ∀ p : Nat.Primes, Mat2 ℚ_[p.val],
      (∀ (p : Nat.Primes) (t : ℚ_[p.val]), A p ≠ t • (1 : Mat2 ℚ_[p.val])) ∧
      ∀ p g, A p * (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (d.tate g p).val =
        (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (d.tate g p).val * A p := by
  obtain ⟨B,hB,rep⟩ := entry77_cm_betti d f ns a acts
  refine ⟨fun p => (Int.castRingHom ℚ_[p.val]).mapMatrix B,
    fun p => n25ScalarDescent B hB ℚ_[p.val],?_⟩
  intro p g
  have commute := n25IntegralCommutation d B f defined rep p g
  have liftB : (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix
      ((Int.castRingHom ℤ_[p.val]).mapMatrix B) =
      (Int.castRingHom ℚ_[p.val]).mapMatrix B := by
    ext
    simp
  dsimp only
  rw [← liftB,← map_mul,← map_mul]
  exact congrArg (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix commute

#print axioms n25DefinedCMAction
end Q484.Katz
