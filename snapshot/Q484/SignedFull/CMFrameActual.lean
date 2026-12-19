import Q484.SignedFull.FiniteTests
import Q484.Signed.CMMarkField

namespace Q484.Signed
open Q484.Height Q484.HeightGrid Q484.Crystal
open scoped Classical

variable {I K : Type} [Field K] [CharZero K] [LinearOrder I]

noncomputable def cmFrameFromFibre (g : Kˣ →* Multiplicative K) (S : K → K)
    (q chi s : I → K) (y : PairIndex I → K) (b : K) :
    MarkParam I (PairIndex I) → K :=
  let t := fun i => chi i - 1 / s i
  Sum.elim (Sum.elim (fun i => if i.2 = 0 then q i.1 else t i.1)
    (fun e => bernardiUpperLog g (y e / s e.val.2 * S (q e.val.1) * S (q e.val.2) /
      S (q e.val.1 + q e.val.2)) + t e.val.1 * q e.val.2 + b * q e.val.1 * q e.val.2)) chi

theorem cmFrameFromFibre_eq (g : Kˣ →* Multiplicative K) (S : K → K)
    (q chi s d : I → K) (D y : PairIndex I → K) (b : K)
    (hs : ∀ i, s i ≠ 0)
    (hy : ∀ e, y e = s e.val.2 * D e / (d e.val.1 * d e.val.2)) :
    cmFrameFromFibre g S q chi s y b = cmReceivingFrame g S q chi s d D b := by
  funext j
  rcases j with ((i|e)|i)
  · rfl
  · have he : y e / s e.val.2 * S (q e.val.1) * S (q e.val.2) /
        S (q e.val.1 + q e.val.2) = D e * S (q e.val.1) * S (q e.val.2) /
        (d e.val.1 * d e.val.2 * S (q e.val.1 + q e.val.2)) := by
      rw [hy, div_right_comm, mul_div_cancel_left₀ _ (hs _)]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    simp only [cmFrameFromFibre, cmReceivingFrame, Sum.elim_inl, Sum.elim_inr, cmCentralValue, he]
  · rfl

variable [Fintype I] [Fintype (PairIndex I)] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))]

theorem cmPhysicalSupply_from_fibre (g : Kˣ →* Multiplicative K) (S : K → K)
    (q chi s d : I → K) (D y : PairIndex I → K) (b : K)
    (hs : ∀ i, s i ≠ 0)
    (hy : ∀ e, y e = s e.val.2 * D e / (d e.val.1 * d e.val.2))
    (e n : ℤ) (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : PairIndex I → ℂ)
    (hn : n ≠ 0) (hU : U.det ≠ 0)
    (batch : CMStoppedMatrices (fun j : PairIndex I => j.val.1) (fun j => j.val.2)
      e n U v z (cmMarkLift (cmFrameFromFibre g S q chi s y b))) :
    CMPhysicalSupply (fun j : PairIndex I => j.val.1) (fun j => j.val.2)
      (cmReceivingFrame g S q chi s d D b) := by
  let x := cmFrameFromFibre g S q chi s y b
  exact .make (cmMarkField x).val (cmMarkLift x)
    (cmFrameFromFibre_eq g S q chi s d D y b hs hy) e n U v z hn hU batch

#print axioms cmFrameFromFibre_eq
#print axioms cmPhysicalSupply_from_fibre

theorem cmFiniteGrid_of_fibre_batch (F : Subfield K)
    (g : Kˣ →* Multiplicative K) (S : K → K)
    (q chi fibre : I → K) (s : I → Fˣ) (d : I → F) (D y : PairIndex I → Fˣ) (b : K)
    (hs : ∀ i, ((s i : F) : K) = fibre i)
    (hy : ∀ e, ((y e : F) : K) = fibre e.val.2 * ((D e : F) : K) /
      ((d e.val.1 : K) * (d e.val.2 : K)))
    (e n : ℤ) (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : PairIndex I → ℂ)
    (hn : n ≠ 0) (hU : U.det ≠ 0)
    (batch : CMStoppedMatrices (fun j : PairIndex I => j.val.1) (fun j => j.val.2)
      e n U v z (cmMarkLift (cmFrameFromFibre g S q chi (fun i => ((s i : F) : K))
        (fun j => ((y j : F) : K)) b))) :
    ∃ U, HasMarkedGrids U (projectMarks (cmReceivingFrame g S q chi
      (fun i => ((s i : F) : K)) (fun i => (d i : K)) (fun j => ((D j : F) : K)) b)) := by
  apply CMPhysicalSupply.grids (row := fun j : PairIndex I => j.val.1) (col := fun j => j.val.2)
  refine cmPhysicalSupply_from_fibre g S q chi _ _ _ (fun j => ((y j : F) : K)) b
    ?_ ?_ e n U v z hn hU batch
  · intro i
    exact (map_ne_zero_iff F.subtype F.subtype.injective).mpr (s i).ne_zero
  · intro j
    rw [hy, hs]

#print axioms cmFiniteGrid_of_fibre_batch

theorem cmFiniteGrid_of_fibre_grids (F : Subfield K)
    (g : Kˣ →* Multiplicative K) (S : K → K)
    (q chi fibre : I → K) (s : I → Fˣ) (d : I → F) (D y : PairIndex I → Fˣ) (b : K)
    (hs : ∀ i, ((s i : F) : K) = fibre i)
    (hy : ∀ e, ((y e : F) : K) = fibre e.val.2 * ((D e : F) : K) /
      ((d e.val.1 : K) * (d e.val.2 : K)))
    (grids : ∃ U, HasMarkedGrids U (projectMarks (cmFrameFromFibre g S q chi
      (fun i => ((s i : F) : K)) (fun j => ((y j : F) : K)) b))) :
    ∃ U, HasMarkedGrids U (projectMarks (cmReceivingFrame g S q chi
      (fun i => ((s i : F) : K)) (fun i => (d i : K)) (fun j => ((D j : F) : K)) b)) := by
  have eq := cmFrameFromFibre_eq g S q chi (fun i => ((s i : F) : K))
    (fun i => (d i : K)) (fun j => ((D j : F) : K)) (fun j => ((y j : F) : K)) b
    (fun i => (map_ne_zero_iff F.subtype F.subtype.injective).mpr (s i).ne_zero)
    (fun j => by rw [hy, hs])
  rw [← eq]
  exact grids

#print axioms cmFiniteGrid_of_fibre_grids
end Q484.Signed
