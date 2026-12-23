import JMapHeightU10Labels
import Q484.CompareFull.WeightedGrid
namespace Q484.OneEquation
open Q484.CompareFull Q484.Smooth
open scoped Matrix Classical NumberField
set_option maxHeartbeats 2400000

private theorem nodeEval12 {L K V : Type} [Field L] [Field K] [Algebra L K]
    (x : V → ℤ) (P : MvPolynomial V L) :
    MvPolynomial.eval (fun j => (x j : K)) (MvPolynomial.map (algebraMap L K) P) =
    algebraMap L K (MvPolynomial.eval (fun j => (x j : L)) P) := by
  have e : (MvPolynomial.eval (fun j => (x j : K))).comp (MvPolynomial.map (algebraMap L K)) =
      (algebraMap L K).comp (MvPolynomial.eval (fun j => (x j : L))) := by
    ext <;> simp
  exact DFunLike.congr_fun e P

theorem n12_prolonged_direction {L K V : Type} [Field L] [Field K] [NumberField K]
    [Algebra L K] [Algebra L ℂ] [Fintype V] {k d sz : ℕ}
    (places : Finset (Ideal (𝓞 K))) (grid : Ideal (𝓞 K) → V → Fin sz → ℤ)
    (reps : Ideal (𝓞 K) → (V → Fin sz) → Finset (K →ₐ[ℚ] ℂ))
    (H : (Fin k → Fin d) → MvPolynomial V L)
    (matrix : Matrix (Fin d) (Fin d) (MvPolynomial V L))
    (τ : ℂ) (D : Matrix (Fin d) (Fin d) ℂ)
    (M : Ideal (𝓞 K) → (V → Fin sz) → (K →ₐ[ℚ] ℂ) → Matrix (Fin d) (Fin d) ℂ)
    (hOver : ∀ v ∈ places, ∀ i, ∀ φ ∈ reps v i,
      φ.toRingHom.comp (algebraMap L K) = algebraMap L ℂ)
    (orbit : ∀ v ∈ places, ∀ i, ∀ φ ∈ reps v i,
      τ • (M v i φ)⁻¹ = D * ((matrix.map
        (MvPolynomial.eval (fun j => (grid v j (i j) : L)))).map (algebraMap L K)).map φ.toRingHom) :
    let h₁ := fun v (i : V → Fin sz) j => MvPolynomial.eval (fun a => (grid v a (i a) : K))
      (MvPolynomial.map (algebraMap L K) (H j))
    (∀ v ∈ places, ∀ i, ∀ φ ∈ reps v i, ∀ x : L, φ (algebraMap L K x) = algebraMap L ℂ x) ∧
    ∀ v ∈ places, ∀ i, ∀ φ ∈ reps v i,
      let x := fun a => grid v a (i a)
      globalFullTransform (fun _ : Fin k => (τ • (M v i φ)⁻¹)ᵀ) (fun j => φ (h₁ v i j)) =
        weightedSampleDirection φ H x (fun _ : Fin k =>
          (D * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun j => (x j : ℂ))))ᵀ) := by
  intro h₁
  refine ⟨fun v hv i φ hφ a => DFunLike.congr_fun (hOver v hv i φ hφ) a,?_⟩
  intro v hv i φ hφ x
  let B := matrix.map (MvPolynomial.eval (fun j => (x j : L)))
  have labels := u10Labels (algebraMap L ℂ) (fun p : ↥(reps v i) => p.val.toRingHom)
    (fun p => hOver v hv i p.val p.property) τ D (fun _ : Unit => B)
    (fun p _ => M v i p.val) (fun p _ => orbit v hv i p.val p.property)
  have mat : B.map (algebraMap L ℂ) =
      matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun j => (x j : ℂ))) := by
    have e : (algebraMap L ℂ).comp (MvPolynomial.eval (fun j => (x j : L))) =
        MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun j => (x j : ℂ)) := by
      ext <;> simp
    ext a b
    exact DFunLike.congr_fun e (matrix a b)
  have hmat : τ • (M v i φ)⁻¹ = D * B.map (algebraMap L ℂ) := labels.2.1 ⟨φ,hφ⟩ ()
  rw [mat] at hmat
  have ht : h₁ v i = fun j => algebraMap L K (MvPolynomial.eval (fun a => (x a : L)) (H j)) :=
    funext fun j => nodeEval12 x (H j)
  rw [hmat,ht]
  rfl
#print axioms n12_prolonged_direction
end Q484.OneEquation
