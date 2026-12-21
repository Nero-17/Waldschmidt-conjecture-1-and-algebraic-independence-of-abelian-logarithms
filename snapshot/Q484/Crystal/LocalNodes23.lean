import Q484.OneEquation.NodeGrid

namespace Q484.Crystal.NeroFirstCopy
open Q484.Division Q484.Local Q484.CompareFull MvPolynomial
open scoped NumberField Classical
open NumberField IsDedekindDomain

private theorem localEval23 {L R T ι : Type} [Field L] [Field R] [Field T]
    (τ : L →+* R) (Γ : ι → R) (ρ : R →+* T) (j : L →+* T)
    (h : ∀ x, ρ (τ x) = j x) :
    ρ.comp (eval₂Hom τ Γ) = eval₂Hom j (ρ ∘ Γ) := by
  ext x
  · simp [h]
  · simp

theorem localNodes23 {L R ι W : Type} [Field L] [NumberField L] [Field R]
    (K : Type) [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
    (p : ℕ) [Fact p.Prime] (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal]
    [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (τ : L →+* R) (Γ : ι → R) (A : W → MvPolynomial ι L) (origin : W → L)
    (heval : (fun w => eval₂Hom τ Γ (A w)) = τ ∘ origin)
    (lift : ∀ v, ∃ ρ : R →+* receiveField K p v₀ v,
      ∀ x, ρ (τ x) = algebraMap K (receiveField K p v₀ v) (algebraMap L K x)) :
    ∃ ρ : ∀ v, R →+* receiveField K p v₀ v,
      (∀ v x, ρ v (τ x) = algebraMap K (receiveField K p v₀ v) (algebraMap L K x)) ∧
      ∀ v w, eval₂Hom ((algebraMap K (receiveField K p v₀ v)).comp (algebraMap L K))
        (ρ v ∘ Γ) (A w) = algebraMap K (receiveField K p v₀ v) (algebraMap L K (origin w)) := by
  choose ρ h using lift
  refine ⟨ρ, h, ?_⟩
  intro v w
  rw [← localEval23 τ Γ (ρ v) _ (h v), RingHom.comp_apply]
  exact (congrArg (ρ v) (congrFun heval w)).trans (h v (origin w))

#print axioms localNodes23
end Q484.Crystal.NeroFirstCopy
