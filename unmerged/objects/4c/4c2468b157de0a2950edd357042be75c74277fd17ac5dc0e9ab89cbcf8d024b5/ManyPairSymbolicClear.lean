import Q484.JointCrystal.ManyPairSymbolClear
import Q484.JointCrystal.ManyPairJetClear
import Q484.JointCrystal.ManyPairSymbolicSplit
import Q484.HeightFull.ChosenPsiNorm

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Q484.Height.MarkedProjection Q484.HeightGrid
open Q484.Smooth Q484.Readout Matrix MvPolynomial NumberField
open scoped Classical
set_option maxHeartbeats 2800000
variable {ι V K F : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (h : Fin d ≃ Q484.CrystalFull.Letter ι) (lift : ι × Fin 5 → V)
  [Field K] [CharZero K] [Field F] [NumberField F] [Algebra K F]

theorem manyPairSymbolicClear (g₂ : Option ι × Fin 2 → K) {U : Type}
    (q : U → MvPolynomial (Unit × P (fun _ : Option ι × Fin 2 => Empty)) K)
    (pt : Unit → P (fun _ : Option ι × Fin 2 => Empty) → F)
    (J D e : ℕ) (I B H : Ideal (𝓞 F))
    (hd : ∀ u, (q u).totalDegree ≤ D)
    (he : ∀ i j, (manyPairAxes h g₂ i j).totalDegree ≤ e)
    (hq : ∀ u m, IdealClears I (algebraMap K F ((q u).coeff m)))
    (hw : ∀ i j m, IdealClears B (algebraMap K F ((manyPairAxes h g₂ i j).coeff m)))
    (hx : ∀ j, IdealClears H (ratio pt j))
    (u : U) (k : Fin d → ℕ) (hk : (∑ i,k i) ≤ J) :
    gridIdealClear (I * H^D * (B * H^e)^J * factorialIdeal J)
      (manyPairSymbolicJet (denom (fun _ : Option ι × Fin 2 => Empty))
        (manyPairSymbolicW h lift F g₂) q pt u k) := by
  rw [manyPairSymbolicW_eq]
  refine manyPairSymbolicJet_clear _ _ _ _ _ J D e I B H hd ?_ hq ?_ hx
    (manyPairSymbolClear h lift) u k hk
  · intro i j
    unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro m hm
    apply le_trans _ (he i j)
    apply le_totalDegree
    rw [mem_support_iff,coeff_map] at hm
    exact mem_support_iff.mpr (fun h => hm (by rw [h,map_zero]))
  · intro i j m
    rw [coeff_map]
    exact hw i j m


#print axioms manyPairSymbolicClear
end Q484.JointCrystal

