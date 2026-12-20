import Q484.CrystalFull.JointPhaseRect
import Q484.CrystalFull.JointPhaseMovingNode
import Q484.JointCrystal.CurveBoxMarkedFlow

namespace Q484.CrystalFull
open Matrix Q484.Crystal Q484.Height Q484.JointCrystal Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 2200000

variable {I : Type} [LinearOrder I] {d N : ℕ} (h : Fin d ≃ Col I (PairIndex I))
    (a : Node I (PairIndex I) N) (i : I)

def jointMarkMatrix : Matrix (Fin 2) (Fin d) ℤ :=
  jointNodeMatrix a * Matrix.of (fun j k =>
    (if k = h.symm (.log i j) then 1 else 0) +
    if k = h.symm .scalar then ((a (.inl (.inl (i,j)))).val : ℤ) else 0)

theorem jointMarkMatrix_apply (z : Fin d → ℂ) :
    (jointMarkMatrix h a i).map (Int.castRingHom ℂ) *ᵥ z =
    fiveShears (shearAt a) *ᵥ (fun j =>
      z (h.symm (.log i j)) + z (h.symm .scalar) * markAt a (.inl (i,j))) := by
  rw [← jointNode_cast]
  funext u
  simp only [jointMarkMatrix,Matrix.mulVec,dotProduct,Matrix.map_apply,Matrix.mul_apply,
    Matrix.of_apply,map_sum,map_mul,map_add,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_assoc,← Finset.mul_sum]
  congr 1
  simp only [apply_ite (Int.castRingHom ℂ),map_one,map_zero,add_mul,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib]
  simp [markAt]
  ring

variable [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (U Ω : Matrix (Fin 2) (Fin 2) ℂ) (c : Cross I (PairIndex I) ℂ)

theorem joint_mark_increment (hu : Ω * U = (2 * Real.pi * Complex.I) •
    (1 : Matrix (Fin 2) (Fin 2) ℂ)) (x z : Fin d → ℂ) :
    let y := x + ∑ j, z j • symbolDirections
      (curveBoxBasis h U (fiveShears (shearAt a)) (markAt a) c) j
    Ω *ᵥ (fun j => y (h.symm (.log i j))) =
      Ω *ᵥ (fun j => x (h.symm (.log i j))) +
        (jointMarkMatrix h a i).map (Int.castRingHom ℂ) *ᵥ z := by
  intro y
  rw [jointMarkMatrix_apply]
  simp only [y,curveBoxFlow]
  exact curveBoxPeriod_cancel Ω U hu _ _

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Q484.Spread Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout

set_option backward.isDefEq.respectTransparency false in
theorem joint_mark_chart {K F : Type} [Field K] [Field F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (hU : IsAffineOpen C.U) (p : E.parameters (Fin 2)) (good : chartGood p)
    (hu : Ω * U = (2 * Real.pi * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    ∃ D : Fin 2 → Γ(E.total.left, C.U) → Γ(E.total.left, C.U),
      ∀ (a : Node I (PairIndex I) N) (i : I) [Algebra K ℂ] (σ : F →ₐ[K] ℂ)
        (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
          fieldRows E.total ℂ), complexExponential E exp →
      ∀ (P : fieldRows E.total F)
        (hp : P.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U) (u : ρ) (x : Fin d → ℂ),
        restrictPoints E.total (embeddingArrow σ) P =
          exp ((baseCoordinates ℂ p good).symm (Ω *ᵥ (fun j => x (h.symm (.log i j))))) →
      ∃ R : ℝ, 0 < R ∧ ∀ z : Fin d → ℂ, ‖z‖ < R →
        let y := x + ∑ j, z j • symbolDirections
          (curveBoxBasis h U (fiveShears (shearAt a)) (markAt a) c) j
        HasSum (fun k => σ (sectionJet C (fun l s => ∑ j, jointMarkMatrix h a i j l • D j s)
          P hp (C.coord u) k) * ∏ j, z j ^ k j)
          (sectionAt C (C.coord u) (exp ((baseCoordinates ℂ p good).symm
            (Ω *ᵥ (fun j => y (h.symm (.log i j))))))) := by
  obtain ⟨D,hD⟩ := joint_rect_chart (F := F) (E := E) C hU p good
  refine ⟨D,?_⟩
  intro a i _ σ exp he P hp u x hx
  obtain ⟨R,hR,hs⟩ := hD (jointMarkMatrix h a i) σ exp he P hp u
  refine ⟨R,hR,?_⟩
  intro z hz y
  have hy := joint_mark_increment h a i U Ω c hu x z
  dsimp only at hy
  let t := (baseCoordinates ℂ p good).symm
  let q := Ω *ᵥ (fun j => x (h.symm (.log i j)))
  let v := (jointMarkMatrix h a i).map (Int.castRingHom ℂ) *ᵥ z
  have step : restrictPoints E.total (embeddingArrow σ) P + exp (t v) =
      exp (t (Ω *ᵥ (fun j => y (h.symm (.log i j))))) := by
    calc
      _ = exp (t q) + exp (t v) := congrArg (fun u => u + exp (t v)) hx
      _ = exp (t (q + v)) := by rw [map_add t,map_add exp]
      _ = _ := congrArg (fun w => exp (t w)) hy.symm
  have hh := hs z hz
  change HasSum _ (sectionAt C (C.coord u) (exp (t (Ω *ᵥ (fun j => y (h.symm (.log i j)))))))
  rw [show sectionAt C (C.coord u) (exp (t (Ω *ᵥ (fun j => y (h.symm (.log i j)))))) =
    sectionAt C (C.coord u) (restrictPoints E.total (embeddingArrow σ) P + exp (t v)) from
      congrArg (sectionAt C (C.coord u)) step.symm]
  exact hh

end Q484.CrystalFull
