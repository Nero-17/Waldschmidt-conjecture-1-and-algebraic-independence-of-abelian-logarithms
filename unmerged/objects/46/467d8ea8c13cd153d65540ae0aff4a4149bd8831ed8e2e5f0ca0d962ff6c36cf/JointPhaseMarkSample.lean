import Q484.CrystalFull.JointPhaseMarkMatrix
import Q484.CrystalFull.JointPhaseMarkPoint
import Q484.CrystalFull.JointPhasePullback

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical Topology Matrix
namespace Q484.CrystalFull
open Q484.Spread Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout
open Q484.Crystal Q484.Height Q484.JointCrystal Q484.FourierCut
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

variable {I : Type} [LinearOrder I] {d M N : ℕ} [NeZero N]
    (h : Fin d ≃ Col I (PairIndex I)) (a : Node I (PairIndex I) M) (i : I)
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (U Ω : Matrix (Fin 2) (Fin 2) ℂ) (c : Cross I (PairIndex I) ℂ)

noncomputable def jointSampleGrid (x : Fin d → ZMod N) (j : Fin d) : ℂ :=
  (Q484.FourierCut.gridPoint (torsionEquiv d N x) j : ℂ)

theorem joint_mark_origin {A L : Type} [AddCommGroup A] [AddCommGroup L]
    (β : killedBy N A ≃+ ZMod N × ZMod N)
    (inc : A →+ L) (e : (Fin 2 → ℂ) →+ L)
    (ht : ∀ j : Fin 2, inc (curveBoxTorsion β (Pi.single j 1)) =
      e (Ω *ᵥ (Pi.single j ((N : ℂ)⁻¹)))) (x : Fin d → ZMod N) :
    inc (curveBoxTorsion β (curveBoxPair h (.inl i) x)) =
      e (jointMarkPath h a i U Ω c (jointSampleGrid x) 0) := by
  rw [joint_mark_path_zero,joint_mark_period β inc e Ω ht]
  simp only [jointSampleGrid,Q484.FourierCut.gridPoint,torsionEquiv,Equiv.coe_fn_mk,
    Complex.ofReal_div,Complex.ofReal_natCast,curveBoxPair,curveBoxColumn]

theorem joint_mark_sample {K F : Type} [Field K] [Field F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (hU : IsAffineOpen C.U) (p : E.parameters (Fin 2)) (good : chartGood p)
    (hu : Ω * U = (2 * Real.pi * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    ∃ D : Fin 2 → Γ(E.total.left, C.U) → Γ(E.total.left, C.U),
      ∀ [Algebra K ℂ] (σ : F →ₐ[K] ℂ)
        (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
          fieldRows E.total ℂ), complexExponential E exp →
      ∀ (β : killedBy N (fieldRows E.total F) ≃+ ZMod N × ZMod N),
        (∀ j : Fin 2, restrictPoints E.total (embeddingArrow σ) (curveBoxTorsion β (Pi.single j 1)) =
          exp ((baseCoordinates ℂ p good).symm (Ω *ᵥ (Pi.single j ((N : ℂ)⁻¹))))) →
      ∀ (x : Fin d → ZMod N),
      let P := curveBoxTorsion β (curveBoxPair h (.inl i) x)
      ∀ (hx : P.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U) (u : ρ),
      ∃ R : ℝ, 0 < R ∧ ∀ w : Fin d → ℂ, ‖w‖ < R →
        HasSum (fun k => σ (sectionJet C (fun l s => ∑ j, jointMarkMatrix h a i j l • D j s)
          P hx (C.coord u) k) * ∏ j, w j ^ k j)
          (sectionAt C (C.coord u) (exp ((baseCoordinates ℂ p good).symm
            (jointMarkPath h a i U Ω c (jointSampleGrid x) w)))) := by
  obtain ⟨D,hD⟩ := joint_rect_pullback (F := F) (E := E) C hU p good
  refine ⟨D,?_⟩
  intro _ σ exp he β ht x P hx u
  exact hD (jointMarkMatrix h a i) σ exp he P hx u
    (jointMarkPath h a i U Ω c (jointSampleGrid x))
    (joint_mark_path h a i U Ω c hu (jointSampleGrid x))
    (joint_mark_origin h a i U Ω c β (restrictPoints E.total (embeddingArrow σ))
      (exp.comp (baseCoordinates ℂ p good).symm.toLinearMap.toAddMonoidHom) ht x)

end Q484.CrystalFull
