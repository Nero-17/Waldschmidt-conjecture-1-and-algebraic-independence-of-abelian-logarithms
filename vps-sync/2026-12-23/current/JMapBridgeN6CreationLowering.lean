import Mathlib

namespace Q484.Projection

/- N6Kodaira: apply at the stable argument of the finite block construction
feeding n6BlockHarmonicJet. Instantiate V by the increasing creation spans
of the actual sections, prove the initial kernel condition and obtain G
from the geometric commutator on the same core. Finite dimensionality,
density of the union, curvature and the section representatives still
require the original geometric inputs. -/
theorem n6CreationLowering {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]
    (D A : I → E →ₗ[ℝ] E) (G : I → I → ℝ)
    (V : ℕ → Submodule ℝ E) (mono : Monotone V)
    (step : ∀ n, V (n+1) = V n ⊔ ⨆ i, (V n).map (A i))
    (kill : ∀ j, ∀ x ∈ V 0, D j x = 0)
    (comm : ∀ j i x, D j (A i x) = A i (D j x) + G j i • x) :
    (∀ n j, ∀ x ∈ V (n+1), D j x ∈ V n) ∧
    let P : E →ₗ[ℝ] E := ∑ i, (A i).comp (D i)
    ∀ n, ∀ x ∈ V n, P x ∈ V n := by
  have raise (n : ℕ) (i : I) (x : E) (hx : x ∈ V n) : A i x ∈ V (n+1) := by
    have incl : (V n).map (A i) ≤ V (n+1) := by
      rw [step n]
      exact le_sup_of_le_right (le_iSup (fun k => (V n).map (A k)) i)
    exact incl ⟨x,hx,rfl⟩
  have lower (n : ℕ) (j : I) : V (n+1) ≤ (V n).comap (D j) := by
    induction n with
    | zero =>
      rw [step 0]
      refine sup_le ?_ (iSup_le fun i => ?_)
      · intro x hx
        change D j x ∈ V 0
        rw [kill j x hx]
        exact (V 0).zero_mem
      · rintro _ ⟨x,hx,rfl⟩
        change D j (A i x) ∈ V 0
        rw [comm, kill j x hx, map_zero, zero_add]
        exact (V 0).smul_mem _ hx
    | succ n ih =>
      rw [step (n+1)]
      refine sup_le ?_ (iSup_le fun i => ?_)
      · intro x hx
        exact mono (Nat.le_succ n) (show D j x ∈ V n from ih hx)
      · rintro _ ⟨x,hx,rfl⟩
        change D j (A i x) ∈ V (n+1)
        rw [comm]
        exact (V (n+1)).add_mem (raise n i (D j x) (ih hx))
          ((V (n+1)).smul_mem _ hx)
  refine ⟨fun n j _ hx => lower n j hx,?_⟩
  intro P n x hx
  simp only [P, LinearMap.sum_apply, LinearMap.comp_apply]
  apply (V n).sum_mem
  intro i _
  cases n with
  | zero =>
    rw [kill i x hx, map_zero]
    exact (V 0).zero_mem
  | succ n => exact raise n i (D i x) (lower n i hx)

#print axioms n6CreationLowering
end Q484.Projection
