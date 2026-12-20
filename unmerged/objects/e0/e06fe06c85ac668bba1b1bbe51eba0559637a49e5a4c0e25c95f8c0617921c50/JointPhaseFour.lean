import Q484.CrystalFull.JointPhaseTube
import Q484.CrystalFull.JointPhaseColumns

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical Topology
namespace Q484.CrystalFull
open Q484.Spread Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout Q484.FourierCut Q484.Crystal Q484.JointCrystal Q484.Height
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d N : ℕ} [NeZero N]
    (h : Fin d ≃ Col I (PairIndex I)) (U B : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I (PairIndex I) → ℂ) (c₀ : Cross I (PairIndex I) ℂ)
    (hU₀ : U.det = 2 * Real.pi * Complex.I)

include hU₀ in
theorem joint_four_columns_grid {K F : Type} [Field K] [Field F] [Algebra K F]
    {A : Bool → AbelianVariety K} {E : ∀ s, VectorExtension (A s)} {ρ : Type} [Fintype ρ]
    {base : ∀ s, fieldSource K ⟶ (E s).total}
    (C : ∀ s, RegularChart (E s).total (base s) ρ)
    (hU : ∀ s, IsAffineOpen (C s).U) (c : ∀ s, (E s).parameters (Fin 2))
    (good : ∀ s, chartGood (c s)) :
    ∃ D : ∀ s, Fin 2 → Γ((E s).total.left, (C s).U) → Γ((E s).total.left, (C s).U),
      ∀ [Algebra K ℂ] (σ : F →ₐ[K] ℂ)
        (exp : ∀ s, lieSpace (ambientBase (E s).total ℂ) (baseOrigin ℂ (E s).origin) →+
          fieldRows (E s).total ℂ), (∀ s, complexExponential (E s) (exp s)) →
      ∀ (x : ∀ s, Fin 2 → fieldRows (E s).total F)
        (hx : ∀ s b, (x s b).toMul.left (⊥ : PrimeSpectrum F) ∈ (C s).U),
      ∃ R : ℝ, 0 < R ∧ ∀ (y : Fin d → ZMod N) (r : ℝ), 0 < r → r < R →
      ∀ w : Fin d → ℂ, (∀ j, ‖w j‖ = 1) →
      ∀ {T : Type} (marked : T → (Fin d → ℕ) → F)
        (z : Unit ⊕ (T ⊕ (Bool × Fin 2 × ρ)) → ℂ),
      z (.inl ()) =
        ((fun i => (Q484.FourierCut.gridPoint (torsionEquiv d N y) i : ℂ)) +
          ∑ j, ((r : ℂ) * w j) • symbolDirections (curveBoxBasis h U B m c₀) j)
          (h.symm .scalar) →
      (∀ u, HasSum (fun k => σ (marked u k) * ∏ j, ((r : ℂ) * w j) ^ k j)
        (z (.inr (.inl u)))) →
      (∀ s b u, z (.inr (.inr (s,b,u))) =
        sectionAt (C s) ((C s).coord u) (restrictPoints (E s).total (embeddingArrow σ) (x s b) +
          exp s ((baseCoordinates ℂ (c s) (good s)).symm
            (fun j => (r : ℂ) * w (jointPureIndex h s b j))))) →
      ∀ u, HasSum (fun k => σ (jointColumnJets h y marked
        (fun s b u => sectionJet (C s) (D s) (x s b) (hx s b) ((C s).coord u)) u k) *
        ∏ j, ((r : ℂ) * w j) ^ k j) (z u) := by
  obtain ⟨D,hD⟩ := joint_four_columns (F := F) (E := E) C hU c good
  refine ⟨D,?_⟩
  intro _ σ exp he x hx
  obtain ⟨R,hR,hs⟩ := hD σ exp he x hx
  refine ⟨R,hR,?_⟩
  intro y r hr hrR w hw T marked z hz hm hp
  refine joint_column_series h U B m c₀ σ.toRingHom hU₀ y r w marked
    (fun s b u => sectionJet (C s) (D s) (x s b) (hx s b) ((C s).coord u))
    z hz hm ?_
  intro s b u
  rw [hp s b u]
  apply hs s b u
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hr.le).mpr ?_) hrR
  intro j
  simp [hw, abs_of_pos hr]

end Q484.CrystalFull
