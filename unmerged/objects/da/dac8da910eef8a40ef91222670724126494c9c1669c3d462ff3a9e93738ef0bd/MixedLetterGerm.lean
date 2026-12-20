import Q484.ReceivingFull.MixedCoord
import Q484.Local.WeightedLetterIdentity
import Q484.Readout.KeepTube
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology Classical
namespace Q484.ChartPhysical
open Q484.Readout Q484.ReceivingFull
open Q484.Geometry Q484.Arch Q484.TangentBase
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} (hexp : complexExponential E exp)
    {n : ℕ} (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ]
      (Fin n → ℂ))
    (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
    (hD : ∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
      ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
        sectionValue C.U (D i s) y.toMul.left hy)

open Q484.Local
set_option maxHeartbeats 2400000
include hexp hD in
theorem mixedLetterGerm {dim d : ℕ} {T : Type}
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin d ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (x : L) (Y : Option (Fin dim) → E.ambientPoints L) (hy : mixedKeep C Y)
    (ψ : L →ₐ[K] ℂ) (q : MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) L) :
    ∀ᶠ ξ in 𝓝 (0 : Fin d → ℂ),
      HasSum (fun k => ψ (letterCoeff q (mixedCoordinates e h C D x Y) k) *
        ∏ j, ξ j ^ k j)
        (MvPolynomial.eval (Sum.elim (fun _ => ψ x + ξ (h.symm (.inl ())))
          (fun ji : Option (Fin dim) × ρ => sectionAt C (C.coord ji.2)
            (restrictPoints E.total (embeddingArrow ψ) (Y ji.1) +
              exp (t.symm (fun r => ξ (mixedBlock e h ji.1 r))))))
          (MvPolynomial.map ψ.toRingHom q)) := by
  have hs : ∀ᶠ ξ in 𝓝 (0 : Fin d → ℂ), ∀ j u,
      HasSum (fun k => ψ (sectionJet C D (Y j) (hy j) (C.coord u) k) *
        ∏ r, ξ (mixedBlock e h j r) ^ k r)
        (sectionAt C (C.coord u) (restrictPoints E.total (embeddingArrow ψ)
          (Y j) + exp (t.symm (fun r => ξ (mixedBlock e h j r))))) := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro u
    obtain ⟨R,hR,hr⟩ := sectionJet_hasSum C hexp t D hD ψ _ (hy j) (C.coord u)
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨R,hR,?_⟩
    intro ξ hξ
    apply hr
    rw [dist_zero_right] at hξ
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg ξ)).mpr
      (fun r => norm_le_pi_norm ξ (mixedBlock e h j r))) hξ
  filter_upwards [hs] with ξ hξ
  apply letterCoeff_sum ψ.toRingHom q (mixedCoordinates e h C D x Y) ξ
  intro u
  rw [mixedCoordinates, dif_pos hy]
  rcases u with ⟨⟩ | ⟨j,v⟩
  · exact
      affineJet_hasSum x (h.symm (.inl ())) ψ.toRingHom ξ
  · exact inflateJet_hasSum ψ.toRingHom (mixedBlock e h j) _ ξ (hξ j v)

end
end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.mixedLetterGerm


