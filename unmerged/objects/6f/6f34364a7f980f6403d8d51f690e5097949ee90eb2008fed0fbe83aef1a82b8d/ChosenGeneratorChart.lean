import Q484.HeightFull.ChosenGeneratorField
import Q484.HeightComplex.FrameChart
namespace Q484.HeightGrid
open Q484.Crystal Q484.Height Q484.Height.MarkedProjection Filter Topology Matrix
noncomputable section
open scoped Classical
variable {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]
    {d : ℕ} (e : Fin d ≃ Col I J) (n : ℂ) (hn : n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (τ : ℂ) (hτ : τ ≠ 0)
    (p : Fin d → ℂ) (u : Col I J → ℂ)

def chosenArguments (y : Fin d → ℂ) : Col I J → ℂ :=
  periodColumns (labelPeriodFrame Ω τ hτ ((normalizedEquiv n hn).symm (y ∘ e.symm)))

def chosenVelocity (n : ℂ) (u : Col I J → ℂ) : Col I J → ℂ
  | .scalar => u .scalar
  | .log i a => -n * u (.log i a)
  | .center j => -n * u (.center j)
  | .moving a b => u (.moving a b)
  | .fixed a b => u (.fixed a b)

theorem chosenArguments_shift (a : ℂ) :
    chosenArguments e n hn Ω τ hτ (chosenPhysicalPoint e n hn Ω τ hτ p (a • u)) =
      chosenArguments e n hn Ω τ hτ p + a • chosenVelocity n u := by
  have hc (y : Col I J → ℂ) : (p + y ∘ e) ∘ e.symm = p ∘ e.symm + y := by
    funext i
    simp
  unfold chosenArguments chosenPhysicalPoint
  rw [hc, map_add, LinearEquiv.symm_apply_apply, map_add, LinearEquiv.apply_symm_apply,
    map_add, map_smul, map_smul]
  have he : periodColumns ((normalizedEquiv n hn).symm u) = chosenVelocity n u := by
    funext j
    cases j with
    | log i a => fin_cases a <;> rfl
    | moving a b => fin_cases a <;> rfl
    | fixed a b => fin_cases a <;> rfl
    | _ => rfl
  rw [he]

def chosenValues {B : Type} {H : B → Type} (E : EllipticChart H)
    (w : Col I J → ℂ) : ChosenGenerator I J → ℂ
  | .inl _ => w .scalar
  | .inr (.inl (i,r)) =>
    ![w (chosenAxis i 1) - E.ζ (w (chosenAxis i 0)), E.X (w (chosenAxis i 0)),
      E.Y (w (chosenAxis i 0))] r
  | .inr (.inr (j,b)) => Complex.exp (if b then w (.center j) else -w (.center j))

theorem chosenVelocity_axis (i : I ⊕ (Fin 2 ⊕ Fin 2)) (a : Fin 2) :
    chosenVelocity n u (chosenAxis i a) = chosenFactor n i * u (chosenAxis i a) := by
  rcases i with i|i|i <;> simp [chosenVelocity,chosenAxis,chosenFactor]

#print axioms chosenArguments_shift
end
end Q484.HeightGrid
