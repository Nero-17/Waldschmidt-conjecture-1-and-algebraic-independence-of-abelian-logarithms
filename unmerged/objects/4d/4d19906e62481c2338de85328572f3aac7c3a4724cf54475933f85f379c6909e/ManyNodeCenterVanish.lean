import Q484.SignedFull.DirectFinalJetFrame
import Q484.CrystalFull.JetTransportAtPoint
namespace Q484.Signed.Direct
open Q484.JointCrystal Q484.Crystal Q484.CrystalFull Matrix MvPowerSeries
noncomputable section
variable {I J ι K : Type} [NormedField K] [CharZero K] [Fintype (Col I J)] [DecidableEq (Col I J)]
    {d : ℕ}

theorem finalSourceVector_center (n : ℕ) (m : MarkIndex I J → K) (z : I ⊕ Fin 2) (t : J) :
    finalSourceVector n m z (.center t) = 0 := by
  funext a
  cases z <;> simp [finalSourceVector, Pi.single_apply]

theorem manyNodeCenterVanish (n : ℕ) (m : MarkIndex I J → K) (label : ι → I ⊕ Fin 2)
    (e : Fin d ≃ Col I J) (U : ι → Matrix (Fin 2) (Fin 2) K)
    (z : ι × Fin 3 → K) (c : ι → K) (t : J) (Q : MvPolynomial (ι × Fin 3) K) :
    let T := jetPointFamily z c (fun i j => U i *ᵥ finalSourceVector n m (label i) (e j))
    pderiv (e.symm (.center t)) (MvPolynomial.aeval T Q) = 0 := by
  intro T
  have hv (i : ι) (a : Fin 3) : pderiv (e.symm (.center t)) (T (i,a)) = 0 := by
    let v := fun j => U i *ᵥ finalSourceVector n m (label i) (e j)
    have he : v (e.symm (.center t)) = 0 := by simp [v,finalSourceVector_center]
    obtain ⟨_,hx,hy,hz⟩ := jetAtPoint_spec (fun b => z (i,b)) (c i) v
    change pderiv _ (jetAtPoint (fun b => z (i,b)) (c i) v a) = 0
    fin_cases a
    · simpa [he] using hx (e.symm (.center t))
    · simpa [he] using hy (e.symm (.center t))
    · simpa [he] using hz (e.symm (.center t))
  induction Q using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    obtain ⟨b,a⟩ := i
    simp [Derivation.leibniz,hp,hv]

#print axioms manyNodeCenterVanish
end
end Q484.Signed.Direct
