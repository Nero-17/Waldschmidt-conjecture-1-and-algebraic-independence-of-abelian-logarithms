import Q484.CrystalFull.JointPhaseMoving
import Q484.CrystalFull.JointPhaseColumns

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical Topology Matrix
namespace Q484.CrystalFull
open Q484.Spread Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout Q484.FourierCut Q484.Crystal Q484.JointCrystal Q484.Height
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d N : ℕ} [NeZero N]
    (h : Fin d ≃ Col I (PairIndex I)) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I (PairIndex I) → ℂ) (c₀ : Cross I (PairIndex I) ℂ)
    (hU₀ : U.det = 2 * Real.pi * Complex.I)

include hU₀ in
theorem joint_four_moving_grid {K F : Type} [Field K] [Field F] [Algebra K F]
    {A : Bool → AbelianVariety K} {E : ∀ s, VectorExtension (A s)} {ρ : Type} [Fintype ρ]
    {base : ∀ s, fieldSource K ⟶ (E s).total}
    (C : ∀ s, RegularChart (E s).total (base s) ρ)
    (hU : ∀ s, IsAffineOpen (C s).U) (c : ∀ s, (E s).parameters (Fin 2))
    (good : ∀ s, chartGood (c s)) :
    ∃ D : ∀ s, Fin 2 → Γ((E s).total.left, (C s).U) → Γ((E s).total.left, (C s).U),
      ∀ (B : Matrix (Fin 2) (Fin 2) ℤ), IsUnit (B.map (Int.castRingHom ℂ)).det →
      let M := fun s : Bool => if s then B else (1 : Matrix (Fin 2) (Fin 2) ℤ)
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
          ∑ j, ((r : ℂ) * w j) • symbolDirections (curveBoxBasis h U (B.map (Int.castRingHom ℂ)) m c₀) j)
          (h.symm .scalar) →
      (∀ u, HasSum (fun k => σ (marked u k) * ∏ j, ((r : ℂ) * w j) ^ k j)
        (z (.inr (.inl u)))) →
      (∀ s b u, z (.inr (.inr (s,b,u))) =
        sectionAt (C s) ((C s).coord u) (restrictPoints (E s).total (embeddingArrow σ) (x s b) +
          exp s ((baseCoordinates ℂ (c s) (good s)).symm
            ((M s).map (Int.castRingHom ℂ) *ᵥ (fun j => (r : ℂ) * w (jointPureIndex h s b j)))))) →
      ∀ u, HasSum (fun k => σ (jointColumnJets h y marked
        (fun s b u => sectionJet (C s) (fun i a => ∑ j, M s j i • D s j a) (x s b) (hx s b) ((C s).coord u)) u k) *
        ∏ j, ((r : ℂ) * w j) ^ k j) (z u) := by
  choose D hD using fun s => joint_moving_chart (F := F) (E := E s)
    (C s) (hU s) (c s) (good s)
  refine ⟨D,?_⟩
  intro B hB M _ σ exp he x hx
  have hM (s : Bool) : IsUnit ((M s).map (Int.castRingHom ℂ)).det := by
    cases s
    · simp [M]
    · exact hB
  have hall : ∀ᶠ z in 𝓝 (0 : Fin 2 → ℂ), ∀ s b u,
      HasSum (fun k => σ (sectionJet (C s) (fun i a => ∑ j, M s j i • D s j a)
        (x s b) (hx s b) ((C s).coord u) k) * ∏ j, z j ^ k j)
        (sectionAt (C s) ((C s).coord u) (restrictPoints (E s).total (embeddingArrow σ) (x s b) +
          exp s ((baseCoordinates ℂ (c s) (good s)).symm ((M s).map (Int.castRingHom ℂ) *ᵥ z)))) := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun b => eventually_all.mpr fun u => ?_
    obtain ⟨r,hr,hs⟩ := hD s (M s) (hM s) σ (exp s) (he s) (x s b) (hx s b) u
    filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℂ) hr] with z hz
    exact hs z (by simpa using hz)
  obtain ⟨R,hR,hs⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨R,hR,?_⟩
  intro y r hr hrR w hw T marked z hz hm hp
  refine joint_column_series h U (B.map (Int.castRingHom ℂ)) m c₀ σ.toRingHom hU₀ y r w marked
    (fun s b u => sectionJet (C s) (fun i a => ∑ j, M s j i • D s j a) (x s b) (hx s b) ((C s).coord u))
    z hz hm ?_
  intro s b u
  rw [hp s b u]
  refine hs (y := fun j => (r : ℂ) * w (jointPureIndex h s b j)) ?_ s b u
  rw [dist_zero_right]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hr.le).mpr ?_) hrR
  intro j
  simp [hw, abs_of_pos hr]

end Q484.CrystalFull
