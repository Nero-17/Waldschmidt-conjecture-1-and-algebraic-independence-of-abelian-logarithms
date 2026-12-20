import Q484.Crystal.ExceptionNeroSquareBasis
import Q484.Crystal.ExceptionNeroSquareMove
import Q484.Crystal.ExceptionNeroSquareSource

namespace Q484.Crystal
open Q484.MixedSlots MvPolynomial

theorem exceptionNeroSquareUnits {d₀ : ℕ} {θ : Type} [Fintype θ] [DecidableEq θ]
    (T : Matrix (Fin d₀) (Fin d₀) (MvPolynomial θ ℚ))
    (E : Fin 3 → Matrix (Fin d₀) (Fin 2) ℚ)
    (α : Fin 3 → ℂ) (ha : LinearIndependent ℚ α) (halg : ∀ i, IsAlgebraic ℚ (α i))
    (u : Fin 2 → ℂ) (hu : u ≠ 0)
    (act : ∀ z : Fin 5 → ℂ, ∃ x : θ → ℂ, ∀ a,
      T.map (eval₂Hom (Rat.castHom ℂ) x) * (E a).map (Rat.castHom ℂ) =
      (E a).map (Rat.castHom ℂ) * fiveShears z) :
    let v := fun (_ : Fin 3) (a : Fin 3) (_ : Unit) => α a
    (∀ l, LinearIndependent ℚ (v l)) ∧
    (∀ l, ∀ b : Unit, ∃ A ∈ Submodule.span ℂ (Set.range (slotSource 2 T)),
      A (neroSquareH E α u) = (fun i => ∑ j, v l j b * (neroSquareBasis E l j i : ℂ))) ∧
    (∀ l j b, IsAlgebraic ℚ (v l j b)) := by
  intro v
  refine ⟨?_,?_,fun _ j _ => halg j⟩
  · intro l
    apply Fintype.linearIndependent_iff.mpr
    intro r h
    apply Fintype.linearIndependent_iff.mp ha r
    simpa [Finset.sum_apply,v] using congrFun h ()
  · intro l b
    let y := fun i => (neroSquareVector l i : ℂ)
    have hy : y ≠ 0 := by
      intro e
      have e₀ := congrFun e 0
      have e₁ := congrFun e 1
      fin_cases l <;> first | norm_num [y,neroSquareVector] at e₀; done | norm_num [y,neroSquareVector] at e₁
    obtain ⟨z,hz⟩ := exceptionNeroSquareMove u y hu hy
    obtain ⟨x,hx⟩ := act z
    refine ⟨slotSource 2 T x,Submodule.subset_span ⟨x,rfl⟩,?_⟩
    rw [exceptionNeroSquareSource E α u T x (fiveShears z) hx, hz]
    funext i
    simp [neroSquareH,neroSquareBasis,Matrix.mulVec,dotProduct,y,v]

#print axioms exceptionNeroSquareUnits
end Q484.Crystal

