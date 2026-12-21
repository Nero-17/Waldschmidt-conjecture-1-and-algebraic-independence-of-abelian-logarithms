import Q484.Perimeter.Raw

namespace Q484.Perimeter
open scoped Classical
noncomputable section

def Raw.restrictScalars1444 {Δ : Set (ℝ × ℝ) → ℝ} (R : Raw ℂ Δ) : Raw ℚ Δ where
  cost S _ p D _ V := R.cost S p D (fun x => (V x : ℂ))
  mono S _ p hp D E _ _ M V hv hc := by
    let A : ∀ i, Matrix (D i) (E i) ℂ := fun i x y => (M i x y : ℂ)
    have eqn : (fun x => (Scalar.contractSites (𝕜 := ℚ) M V x : ℂ)) =
        Scalar.contractSites A (fun x => (V x : ℂ)) := by
      funext x
      simp only [Scalar.contractSites, A, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod]
    have nz {X : Type} {f : X → ℚ} (hf : f ≠ 0) : (fun x => (f x : ℂ)) ≠ 0 := by
      intro heq
      apply hf
      funext x
      have hx : (f x : ℂ) = 0 := congrFun heq x
      exact_mod_cast hx
    rw [eqn]
    exact R.mono S p hp D E A _ (nz hv) (by rw [← eqn]; exact nz hc)
  binary S _ p hp I hi := by
    have eqn : (fun x => (Scalar.fullDiagonal (𝕜 := ℚ) I (Fin 2) x : ℂ)) =
        Scalar.fullDiagonal (𝕜 := ℂ) I (Fin 2) := by
      funext x
      unfold Scalar.fullDiagonal
      split <;> simp_all
    rw [eqn]
    exact R.binary S p hp I hi

end
end Q484.Perimeter
