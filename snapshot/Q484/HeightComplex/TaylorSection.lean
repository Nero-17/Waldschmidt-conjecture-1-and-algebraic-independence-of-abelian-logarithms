import Q484.FourierCut.SectionValue
import Q484.MixedFull.JetPolynomialCost

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology Classical
namespace Q484.Height
open Q484.Readout Q484.Geometry Q484.Arch Q484.TangentBase
open Q484.FourierCut Q484.Mixed MvPolynomial
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {K L ρ U : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
    [Fintype ρ] {n : ℕ} {A : AbelianVariety K} {E : VectorExtension A}

theorem taylorSectionJet (W : Fin n → ρ → MvPolynomial ρ K)
    (q : U → MvPolynomial ρ K) (C : RegularChart E.total E.origin ρ)
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} (h : complexExponential E exp)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ]
      (Fin n → ℂ)) :
    letI := (sectionConstants C).toAlgebra
    ∀ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U)),
    (∀ i j, aeval C.coord (W i j) = D i (C.coord j)) →
    (∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
      ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
        sectionValue C.U (D i s) y.toMul.left hy) →
    ∀ (σ : L →ₐ[K] ℂ) (x : fieldRows E.total L)
      (hx : x.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) (u : U)
      (v : Fin n → Fin n → ℂ) (p : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ),
    AnalyticAt ℂ f p →
    (∀ᶠ z in 𝓝 (0 : Fin n → ℂ), f (p + ∑ j, z j • v j) =
      sectionAt C (aeval C.coord (q u))
        (restrictPoints E.total (embeddingArrow σ) x + exp (t.symm z))) →
    ∀ k : Fin n → ℕ, holoMultiDeriv v k f p / (∏ j, ((k j).factorial : ℂ)) =
      aeval (fun i => σ (sectionValue C.U (C.coord i) x.toMul.left hx)) (mixedJetPoly W q u k) := by
  letI := (sectionConstants C).toAlgebra
  intro D hW hD σ x hx u v p f hf he k
  exact (holoMultiDeriv_sectionJet C h t (fun i => D i) hD σ x hx
    (aeval C.coord (q u)) v p hf he k).trans (mixedJetPoly_section W q C D hW σ x hx u k)

end
end Q484.Height
