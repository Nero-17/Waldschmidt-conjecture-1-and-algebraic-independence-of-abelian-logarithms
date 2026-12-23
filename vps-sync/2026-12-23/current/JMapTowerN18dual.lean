import Q484.Height.EllipticImage

namespace Q484.Height
variable {I : Type} {K : Type*} [LinearOrder I] [Field K]

theorem n18_dual_marking {A : Type*} [AddCommGroup A]
    (g : A →+ A) (q : I → A) (j : PairIndex I) (k : I) :
    g ((Pi.single j.val.1 (q j.val.2) : I → A) k) - (Pi.single j.val.1 (q j.val.2) : I → A) k =
      (Pi.single j.val.1 (g (q j.val.2) - q j.val.2) : I → A) k := by
  by_cases hk : k = j.val.1
  · subst k
    simp
  · simp [Pi.single_eq_of_ne hk]

/-- On the torsion field the target action is trivial. The dual negative
transpose is computed with the same alternating pairing for every character. -/
theorem n18_dual {E Γ : Type*} (translate : Γ → E → E)
    (v : E → I → K × K) (u : Γ → I → K × K)
    (B : (K × K) →ₗ[K] (K × K) →ₗ[K] K)
    (alt : ∀ x, B x x = 0) (perfect : ∀ x, (∀ y, B x y = 0) → x = 0)
    (pair : PairIndex I → E → (K × (K × K) →+ K))
    (weil : ∀ j y w, pair j y (0,w) = B (v y j.val.1) w)
    (pure : ∀ g y, v (translate g y) = v y)
    (dual : ∀ g j y, pair j (translate g y) (1,u g j.val.2) = pair j y (1,0)) :
    ∃ ε : K, ε ≠ 0 ∧ ε = B (1,0) (0,1) ∧ ∀ g (j : PairIndex I) y,
      pair j (translate g y) (1,0) - pair j y (1,0) =
        -(ε * markDet (v y j.val.1) (u g j.val.2)) := by
  refine ⟨_,oriented_weil_nonzero B alt perfect,rfl,?_⟩
  intro g j y
  have he := dual g j y
  rw [show ((1,u g j.val.2) : K × (K × K)) =
    (1,0) + (0,u g j.val.2) by simp, map_add, weil, pure, oriented_weil B alt] at he
  rw [← he]
  abel

theorem n18_dual_sign (B : (K × K) →ₗ[K] (K × K) →ₗ[K] K)
    (alt : ∀ x, B x x = 0) (orient : B (1,0) (0,1) = 1 ∨ B (1,0) (0,1) = -1)
    (v u : I → K × K) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ ∀ j : PairIndex I,
      B (v j.val.1) (u j.val.2) = ε * markDet (v j.val.1) (u j.val.2) :=
  ⟨_,orient,fun _ => oriented_weil B alt _ _⟩
end Q484.Height
