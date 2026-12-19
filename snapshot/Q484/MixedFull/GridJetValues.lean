import Q484.MixedFull.GridSectionJets

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.Division Q484.AddGauss Q484.Spread Q484.Readout Q484.TangentBase Q484.General
noncomputable section
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {K : Type} [Field K] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {n : ℕ}
    {ρ : Type} [Fintype ρ] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ)
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}

theorem mixed_jet_polynomial (gen : Function.Surjective (MvPolynomial.aeval (R := K) C.coord))
    (hexp : Q484.Arch.complexExponential E exp)
    (c : E.parameters (Fin n)) (hc : E.goodParameters c) :
    letI := (sectionConstants C).toAlgebra
    ∀ D : Fin n → Derivation K Γ(E.total.left, C.U) Γ(E.total.left, C.U),
    SectionDirectionsL (E := E) C c hc (fun i => D i) →
    ∀ s : Γ(E.total.left,C.U), ∃ P : (Fin n → ℕ) → MvPolynomial ρ K,
      ∀ {F L : Type} [Field F] [CharZero F] [Algebra K F] [Field L] [Algebra K L]
        (_ : F →ₐ[K] ℂ) (σ : F →ₐ[K] L) (y : E.ambientPoints F)
        (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U) (k : Fin n → ℕ),
        σ (sectionJet C (fun i => D i) y hy s k) =
          MvPolynomial.aeval (fun i => σ (sectionValue C.U (C.coord i) y.toMul.left hy)) (P k) := by
  letI := (sectionConstants C).toAlgebra
  intro D hD s
  choose P hP using fun k : Fin n → ℕ => gen (orderedDeriv
    (fun j m f => sectionConstants C (m.factorial : K)⁻¹ * (D j)^[m] f) k s)
  refine ⟨P,?_⟩
  intro F L _ _ _ _ _ τ σ y hy k
  let ev : Γ(E.total.left,C.U) →ₐ[K] F :=
    { sectionRing C y.toMul hy with commutes' := sectionRing_constants C y.toMul hy }
  have eq : (σ.comp ev).comp (MvPolynomial.aeval (R := K) C.coord) =
      MvPolynomial.aeval (R := K) (fun i => σ (sectionValue C.U (C.coord i) y.toMul.left hy)) := by
    ext i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    rfl
  rw [← ordered_sectionJet C hexp c hc τ y hy s D hD, ← eq, AlgHom.comp_apply, hP]
  rfl

end
end Q484.Mixed
