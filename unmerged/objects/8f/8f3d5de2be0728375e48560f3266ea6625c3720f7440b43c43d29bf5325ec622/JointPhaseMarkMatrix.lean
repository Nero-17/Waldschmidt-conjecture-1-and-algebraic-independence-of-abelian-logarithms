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
  exact curveBoxPeriod_cancel Ω U hu (fun j => x (h.symm (.log i j)))
    (fiveShears (shearAt a) *ᵥ (fun j =>
      z (h.symm (.log i j)) + z (h.symm .scalar) * markAt a (.inl (i,j))))


noncomputable def jointMarkPath (x z : Fin d → ℂ) : Fin 2 → ℂ :=
  let y := x + ∑ j, z j • symbolDirections
    (curveBoxBasis h U (fiveShears (shearAt a)) (markAt a) c) j
  Ω *ᵥ (fun j => y (h.symm (.log i j)))

theorem joint_mark_path_zero (x : Fin d → ℂ) :
    jointMarkPath h a i U Ω c x 0 = Ω *ᵥ (fun j => x (h.symm (.log i j))) := by
  simp [jointMarkPath]

theorem joint_mark_path (hu : Ω * U = (2 * Real.pi * Complex.I) •
    (1 : Matrix (Fin 2) (Fin 2) ℂ)) (x z : Fin d → ℂ) :
    jointMarkPath h a i U Ω c x z = jointMarkPath h a i U Ω c x 0 +
      (jointMarkMatrix h a i).map (Int.castRingHom ℂ) *ᵥ z := by
  rw [joint_mark_path_zero]
  exact joint_mark_increment h a i U Ω c hu x z

end Q484.CrystalFull
