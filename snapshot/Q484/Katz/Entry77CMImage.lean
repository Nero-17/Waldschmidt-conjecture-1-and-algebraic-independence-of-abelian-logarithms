import Q484.JointCrystal.CurveSameDet

namespace Q484.Katz
open Q484.Height Q484.JointCrystal WeierstrassCurve.Affine
attribute [local instance] primeFact weierstrassAction
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {W W₀ : WeierstrassCurve.Affine K}

def entry77Action (A : Mat2 ℤ) (N : ℕ) (v : ZMod N × ZMod N) : ZMod N × ZMod N :=
  (A 0 0 * v.1 + A 0 1 * v.2, A 1 0 * v.1 + A 1 1 * v.2)

theorem entry77_finite_cm (d : CurveBetti W₀ L)
    (A : Mat2 ℤ) (f : AddMonoid.End (Point (W₀.baseChange L)))
    (defined : ∀ (g : L ≃ₐ[K] L) x, f (g • x) = g • f x)
    (N : ℕ) (hn : N ≠ 0)
    (rep : ∀ v, ((d.basis N hn).symm (entry77Action A N v)).val =
      f ((d.basis N hn).symm v).val)
    (g : L ≃ₐ[K] L) :
    (Int.castRingHom (ZMod N)).mapMatrix A * d.finiteMatrix N hn g =
      d.finiteMatrix N hn g * (Int.castRingHom (ZMod N)).mapMatrix A := by
  let b := d.basis N hn
  have comm (v : ZMod N × ZMod N) :
      entry77Action A N (pureColumn N b g v) = pureColumn N b g (entry77Action A N v) := by
    apply b.symm.injective
    apply Subtype.ext
    change (b.symm (entry77Action A N (b (torsionTranslate N g (b.symm v))))).val =
      (b.symm (b (torsionTranslate N g (b.symm (entry77Action A N v))))).val
    rw [show ∀ v, (b.symm (entry77Action A N v)).val = f (b.symm v).val from rep,
      b.symm_apply_apply,b.symm_apply_apply]
    change f (g • (b.symm v).val) = g • (b.symm (entry77Action A N v)).val
    rw [defined,show (b.symm (entry77Action A N v)).val = _ from rep v]
  rw [← d.finiteAction N hn g]
  ext i j
  have h := comm ((1 : Mat2 (ZMod N)) 0 j,(1 : Mat2 (ZMod N)) 1 j)
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  fin_cases j <;> fin_cases i <;>
    simp [entry77Action,b,CurveBetti.finiteMatrix,pureBlock,Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.one_apply, Fin.isValue] at h₁ h₂ ⊢ <;> first | exact h₁ | exact h₂

theorem entry77_cm_image (d : CurveBetti W₀ L) (moving : CurveBetti W L)
    (hdet : ∀ g p, (moving.tate g p).val.det = (d.tate g p).val.det)
    (opened : moving.tate.range.FiniteIndex)
    (A : Mat2 ℤ) (ns : ∀ t : ℤ, A ≠ t • (1 : Mat2 ℤ))
    (f : AddMonoid.End (Point (W₀.baseChange L)))
    (defined : ∀ (g : L ≃ₐ[K] L) x, f (g • x) = g • f x)
    (rep : ∀ N (hn : N ≠ 0) v, ((d.basis N hn).symm (entry77Action A N v)).val =
      f ((d.basis N hn).symm v).val) :
    (moving.tate.range.FiniteIndex ∧
      ∃ B : ∀ p : Nat.Primes, Mat2 ℚ_[p.val],
        (∀ (p : Nat.Primes) (t : ℚ_[p.val]), B p ≠ t • (1 : Mat2 ℚ_[p.val])) ∧
        ∀ p g, B p * (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (d.tate g p).val =
          (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix (d.tate g p).val * B p) ∨
      (moving.sameDetTate d hdet).range.FiniteIndex := by
  refine Or.inl ⟨opened,fun p => (Int.castRingHom ℚ_[p.val]).mapMatrix A,?_,?_⟩
  · intro p t h
    have ht : (A 0 0 : ℚ_[p.val]) = t := by
      simpa using congrArg (fun M : Mat2 ℚ_[p.val] => M 0 0) h
    apply ns (A 0 0)
    ext i j
    apply Int.cast_injective (α := ℚ_[p.val])
    have hij := congrArg (fun M : Mat2 ℚ_[p.val] => M i j) h
    by_cases e : i = j <;> simpa [Matrix.one_apply,e,← ht] using hij
  · intro p g
    have hc : (Int.castRingHom ℤ_[p.val]).mapMatrix A * d.tateMatrix g p =
        d.tateMatrix g p * (Int.castRingHom ℤ_[p.val]).mapMatrix A := by
      apply Matrix.ext
      intro i j
      apply PadicInt.ext_of_toZModPow.mp
      intro n
      have e : (PadicInt.toZModPow (p:=p.val) n).mapMatrix
          ((Int.castRingHom ℤ_[p.val]).mapMatrix A) =
          (Int.castRingHom (ZMod (p.val^n))).mapMatrix A := by ext; simp
      have hm := entry77_finite_cm d A f defined (p.val^n) (pow_ne_zero _ p.property.ne_zero)
        (rep _ _) g
      rw [← e,← d.tateSpec,← map_mul,← map_mul] at hm
      exact congrArg (fun M : Mat2 (ZMod (p.val^n)) => M i j) hm
    have he : (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix
        ((Int.castRingHom ℤ_[p.val]).mapMatrix A) =
        (Int.castRingHom ℚ_[p.val]).mapMatrix A := by ext; simp
    dsimp only
    rw [← he,← map_mul,← map_mul]
    exact congrArg (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix hc

#print axioms entry77_cm_image
end Q484.Katz
