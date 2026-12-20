import Q484.CrystalFull.JointPhaseRect
import Q484.Readout.GridJetValues
import Q484.Readout.SectionEval

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical Topology Matrix
namespace Q484.CrystalFull
open Q484.Spread Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

theorem joint_rect_pullback {K F : Type} [Field K] [Field F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (hU : IsAffineOpen C.U) {n : ℕ} (c : E.parameters (Fin n)) (good : chartGood c) :
    ∃ D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U),
      ∀ {d : ℕ} (B : Matrix (Fin n) (Fin d) ℤ),
      ∀ [Algebra K ℂ] (σ : F →ₐ[K] ℂ)
        (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
          fieldRows E.total ℂ), complexExponential E exp →
      ∀ (x : fieldRows E.total F)
        (hx : x.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U) (u : ρ),
      ∀ (f : (Fin d → ℂ) → Fin n → ℂ),
        (∀ w, f w = f 0 + B.map (Int.castRingHom ℂ) *ᵥ w) →
        restrictPoints E.total (embeddingArrow σ) x = exp ((baseCoordinates ℂ c good).symm (f 0)) →
      ∃ R : ℝ, 0 < R ∧ ∀ w : Fin d → ℂ, ‖w‖ < R →
        HasSum (fun k => σ (sectionJet C (fun i s => ∑ j, B j i • D j s)
          x hx (C.coord u) k) * ∏ j, w j ^ k j)
          (sectionAt C (C.coord u) (exp ((baseCoordinates ℂ c good).symm (f w)))) := by
  obtain ⟨D,hD⟩ := joint_rect_chart (F := F) (E := E) C hU c good
  refine ⟨D,?_⟩
  intro d B _ σ exp he x hx u f hf h0
  obtain ⟨R,hR,hs⟩ := hD B σ exp he x hx u
  refine ⟨R,hR,fun w hw => ?_⟩
  rw [hf w,map_add (baseCoordinates ℂ c good).symm,map_add exp,← h0]
  exact hs w hw

end Q484.CrystalFull
