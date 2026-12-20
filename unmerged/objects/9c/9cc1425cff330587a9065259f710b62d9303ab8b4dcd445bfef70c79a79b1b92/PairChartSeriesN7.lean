import Q484.JointCrystal.PairChartGeneratorN7
import Q484.ChartPhysical.MixedLetterGerm
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology Classical
namespace Q484.MovingCompare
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
theorem pairChartSeriesN7 {dim d : ℕ} {T G : Type} [Fintype G]
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin d ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (x : G → L) (Y : G → Option (Fin dim) → E.ambientPoints L)
    (skipped : Finset G) (hy : ∀ g, g ∉ skipped → mixedKeep C (Y g))
    (ψ : L →ₐ[K] ℂ) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r < R →
      ∀ g, g ∉ skipped → ∀ v : Fin d → ℂ, (∀ j, ‖v j‖ = 1) →
      ∀ j, HasSum (fun α => ψ (mixedCoordinates e h C D (x g) (Y g) j α) *
        ∏ l, ((r : ℂ) * v l) ^ α l)
        (Sum.elim (fun _ : Unit => ψ (x g) + (r : ℂ) * v (h.symm (.inl ())))
          (fun ji : Option (Fin dim) × ρ => sectionAt C (C.coord ji.2)
            (restrictPoints E.total (embeddingArrow ψ) (Y g ji.1) +
              exp (t.symm (fun l => (r : ℂ) * v (mixedBlock e h ji.1 l))))) j) := by
  have hs : ∀ᶠ ξ in 𝓝 (0 : Fin d → ℂ), ∀ g : {g : G // g ∉ skipped}, ∀ j u,
      HasSum (fun α => ψ (sectionJet C D (Y g.val j) (hy g.val g.property j) (C.coord u) α) *
        ∏ l, ξ (mixedBlock e h j l) ^ α l)
        (sectionAt C (C.coord u) (restrictPoints E.total (embeddingArrow ψ)
          (Y g.val j) + exp (t.symm (fun l => ξ (mixedBlock e h j l))))) := by
    apply eventually_all.mpr
    intro g
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro u
    obtain ⟨R,hR,hr⟩ := sectionJet_hasSum C hexp t D hD ψ _ (hy g.val g.property j) (C.coord u)
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨R,hR,?_⟩
    intro ξ hξ
    apply hr
    rw [dist_zero_right] at hξ
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg ξ)).mpr
      (fun l => norm_le_pi_norm ξ (mixedBlock e h j l))) hξ
  obtain ⟨R,hR,hball⟩ := Metric.eventually_nhds_iff.mp hs
  refine ⟨R,hR,?_⟩
  intro r hr hrR g hg v hv j
  let ξ : Fin d → ℂ := fun l => (r : ℂ) * v l
  have hξ : dist ξ 0 < R := by
    rw [dist_zero_right]
    apply lt_of_le_of_lt _ hrR
    apply (pi_norm_le_iff_of_nonneg hr.le).mpr
    intro l
    simp [ξ, norm_mul, hv, Real.norm_of_nonneg hr.le]
  rw [mixedCoordinates, dif_pos (hy g hg)]
  rcases j with ⟨⟩ | ⟨a,b⟩
  · exact affineJet_hasSum (x g) (h.symm (.inl ())) ψ.toRingHom ξ
  · exact inflateJet_hasSum ψ.toRingHom (mixedBlock e h a) _ ξ (hball hξ ⟨g,hg⟩ a b)

end
end Q484.MovingCompare
#print axioms Q484.MovingCompare.pairChartSeriesN7
