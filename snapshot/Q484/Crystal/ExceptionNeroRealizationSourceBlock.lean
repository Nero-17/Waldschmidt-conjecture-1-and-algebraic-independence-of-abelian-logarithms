import Q484.Crystal.ExceptionNeroRealizationSource

namespace Q484.Crystal.NeroFirstCopy
noncomputable section
open scoped Classical
variable {I J F : Type} [Field F] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)
    (R S : I × Fin 4 → Matrix (Fin 2) (Fin 2) F)

def sourceE (a : Label I J) : Matrix (Fin d) (Fin 2) F :=
  Matrix.of fun i j => match e.symm i with
    | .inl _ => 0
    | .inr (b,r) => if b = a then R (original w first a) r j else 0

def sourceP (a : Label I J) : Matrix (Fin 2) (Fin d) F :=
  Matrix.of fun i j => match e.symm j with
    | .inl _ => 0
    | .inr (b,r) => if a = b then S (original w first a) i r else 0

theorem sourceBlock [Fintype I] [Fintype J] (A : I → Matrix (Fin 2) (Fin 2) F)
    (inv : ∀ a, R a * S a = 1) :
    physical w first (fun l => R l * A l.1 * S l) e =
      1 + ∑ a, sourceE w first e R a * (A (original w first a).1 - 1) * sourceP w first e S a := by
  have term (l : I × Fin 4) : R l * (A l.1 - 1) * S l = R l * A l.1 * S l - 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, inv]
  ext i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  rw [Matrix.add_apply, Matrix.sum_apply]
  rcases i with u | ⟨a,r⟩ <;> rcases j with v | ⟨b,s⟩
  · cases u
    cases v
    simp [physical,block,Matrix.mul_apply,sourceE]
  · simp [physical,block,Matrix.mul_apply,sourceE,Matrix.one_apply]
  · simp [physical,block,Matrix.mul_apply,sourceP,Matrix.one_apply]
  · rw [Finset.sum_eq_single a]
    · by_cases h : a = b
      · subst b
        have ht := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M r s)
          (term (original w first a))
        simp [physical,block,Matrix.one_apply,Matrix.mul_apply,sourceE,sourceP] at ht ⊢
        linear_combination -ht
      · simp [physical,block,Matrix.one_apply,Matrix.mul_apply,sourceP,h]
    · intro c _ hc
      simp [sourceE,Matrix.mul_apply,Ne.symm hc]
    · simp

end
end Q484.Crystal.NeroFirstCopy
