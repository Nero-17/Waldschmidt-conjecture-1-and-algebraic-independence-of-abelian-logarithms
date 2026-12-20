import Q484.Readout.SectionDirection
import Q484.Readout.GridJetValues
import Q484.FourierCut.CoordinateBall

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical Topology
namespace Q484.CrystalFull
open Q484.Spread Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout Q484.FourierCut
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

theorem joint_column_chart {K F : Type} [Field K] [Field F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (hU : IsAffineOpen C.U) {n : ℕ} (c : E.parameters (Fin n)) (good : chartGood c) :
    ∃ D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U),
      ∀ [Algebra K ℂ] (σ : F →ₐ[K] ℂ)
        (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
          fieldRows E.total ℂ), complexExponential E exp →
      ∀ {T : Type} [Fintype T] (x : T → fieldRows E.total F)
        (hx : ∀ b, (x b).toMul.left (⊥ : PrimeSpectrum F) ∈ C.U),
      ∃ R : ℝ, 0 < R ∧ ∀ b u (w : Fin n → ℂ), ‖w‖ < R →
        HasSum (fun k => σ (sectionJet C D (x b) (hx b) (C.coord u) k) *
          ∏ j, w j ^ k j)
          (sectionAt C (C.coord u) (restrictPoints E.total (embeddingArrow σ) (x b) +
            exp ((baseCoordinates ℂ c good).symm w))) := by
  obtain ⟨D,hD⟩ := sectionDirections (E := E) C hU c good
  refine ⟨D,?_⟩
  intro _ σ exp he T _ x hx
  have hall : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), ∀ b u,
      HasSum (fun k => σ (sectionJet C D (x b) (hx b) (C.coord u) k) *
        ∏ j, w j ^ k j)
        (sectionAt C (C.coord u) (restrictPoints E.total (embeddingArrow σ) (x b) +
          exp ((baseCoordinates ℂ c good).symm w))) := by
    refine eventually_all.mpr fun b => eventually_all.mpr fun u => ?_
    obtain ⟨r,hr,hs⟩ := sectionJet_hasSum C he (baseCoordinates ℂ c good) D hD σ
      (x b) (hx b) (C.coord u)
    filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℂ) hr] with w hw
    exact hs w (by simpa using hw)
  obtain ⟨R,hR,h⟩ := Metric.eventually_nhds_iff.mp hall
  exact ⟨R,hR,fun b u w hw => h (y := w) (by simpa using hw) b u⟩

end Q484.CrystalFull
