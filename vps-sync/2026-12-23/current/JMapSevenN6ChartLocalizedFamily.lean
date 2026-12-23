import JMapSevenN6ChartTraceBasis
open CategoryTheory AlgebraicGeometry
namespace Q484.Projection
open ProjectiveChart MvPolynomial
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

/-- The pullback on degree-a forms and its h-chart formula are supplied
by the fixed linear system. The scalar comparison is supplied by algebra transport. -/
theorem n6ChartLocalizedFamily {K I : Type} [Field K] {X : Scheme.{0}}
    (e : X ⟶ space I K) [IsClosedImmersion e] (i : I)
    {g n a : ℕ} (P : Fin n → MvPolynomial I K)
    (w : Fin n → Γ(X, e ⁻¹ᵁ U K i))
    (hw : ∀ j, (P j).IsHomogeneous a ∧
      e.app (U K i) (chartEquiv K i (specialize K i (P j))) = w j)
    {S : Type} (pull : {p : MvPolynomial I K // p.IsHomogeneous a} → S)
    (triv : S → Γ(X, e ⁻¹ᵁ U K i))
    (formula : ∀ p, triv (pull p) =
      e.app (U K i) (chartEquiv K i (specialize K i p.val)))
    (q : MvPolynomial (Fin g) K →+* Γ(X, e ⁻¹ᵁ U K i))
    (t : Fin g → Γ(X, e ⁻¹ᵁ U K i)) (ht : ∀ j, q (MvPolynomial.X j) = t j)
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin g) K))
    (original : Algebra K Γ(X, e ⁻¹ᵁ U K i))
    (transport : original = (q.comp (algebraMap K (MvPolynomial (Fin g) K))).toAlgebra)
    (surj : letI := q.toAlgebra
            letI := (q.comp (algebraMap K (MvPolynomial (Fin g) K))).toAlgebra
            Function.Surjective (localizedGenerators (Fin g) K w (q A.det))) :
    let B := Γ(X, e ⁻¹ᵁ U K i)
    letI := original
    ∃ W : Fin n → S, (∀ j, W j = pull ⟨P j,(hw j).1⟩) ∧ (∀ j, triv (W j) = w j) ∧
      Function.Surjective (aeval (R := K) (Sum.elim
        (fun j => algebraMap B (Localization.Away (q A.det)) (t j))
        (Sum.elim (fun j => algebraMap B (Localization.Away (q A.det)) (triv (W j)))
          (fun _ : Unit => IsLocalization.Away.invSelf (q A.det))))) := by
  subst original
  let W : Fin n → S := fun j => pull ⟨P j,(hw j).1⟩
  have hW (j : Fin n) : triv (W j) = w j :=
    (formula ⟨P j,(hw j).1⟩).trans (hw j).2
  refine ⟨W,fun _ => rfl,hW,?_⟩
  simp only [hW, ← ht]
  exact surj
end Q484.Projection
