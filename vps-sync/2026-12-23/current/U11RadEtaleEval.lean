import JMapHeightU11RadFree
import JMapHeightU11RadGood
import JMapHeightU11RadUniversalEtale

namespace Q484.Mixed

/-- The finite free model, including the empty tuple, is evaluated directly
by its universal property. The étale comparison does not replace this model. -/
theorem u11RadEtaleEval {R K L : Type} [CommRing R] [Nontrivial R]
    [Field K] [Field L] [Algebra R L] [Algebra K L]
    (N : ℕ) (hN : 0 < N) (huN : IsUnit (N : R))
    (t : ℕ) (a : Fin t → Rˣ) (y : Fin t → L)
    (hy : ∀ i, y i ^ N = algebraMap R L (a i : R))
    (gen : IntermediateField.adjoin K (Set.range y) = ⊤) :
    ∃ (B : Type) (_ : CommRing B) (_ : Nontrivial B) (_ : Algebra R B),
      Nonempty (Module.Basis (Fin (N^t)) R B) ∧ Module.Finite R B ∧ Algebra.Etale R B ∧
      ∃ (x : Fin t → B) (e : B →ₐ[R] L),
        (∀ i, x i ^ N = algebraMap R B (a i : R)) ∧ e ∘ x = y ∧
        IntermediateField.adjoin K (Set.range (e ∘ x)) = ⊤ := by
  obtain ⟨B, ringB, ntB, algB, ⟨basis⟩, x, hx, universal⟩ := u11RadFree N hN t a
  have et : Algebra.Etale R B := u11RadUniversalEtale N hN huN
    (fun _ _ h => u11RadGoodStep hN h) t a B x hx universal
  obtain ⟨f, ⟨hf, hfx⟩, _⟩ := universal L (algebraMap R L) y hy
  let e : B →ₐ[R] L := { toRingHom := f, commutes' := hf }
  have ev : e ∘ x = y := funext hfx
  refine ⟨B, ringB, ntB, algB, ⟨basis⟩, Module.Finite.of_basis basis, et, x, e, hx, ev, ?_⟩
  rw [ev]
  exact gen

#print axioms u11RadEtaleEval
end Q484.Mixed
