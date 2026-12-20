import Q484.JointCrystal.ManyPairSymbolicExpand
import Q484.JointCrystal.ManyPairSymbolicW
import Q484.JointCrystal.ManyPairSymbolicJet

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height.MarkedProjection MvPolynomial Q484.HeightGrid
noncomputable section
set_option maxHeartbeats 2400000
variable {ι V K : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (h : Fin d ≃ Letter ι) (lift : ι × Fin 5 → V)
  [Field K] [CharZero K] (F : Type) [Field F] [Algebra K F]
  (g₂ : Option ι × Fin 2 → K)

def manyPairAxes (t : Fin d) :=
  frameManyW g₂ (fun _ (j : Empty) => j.elim)
    ⟨0,fun i => if h.symm (i.1,0,i.2) = t then 1 else 0,
      fun i => if h.symm (i.1,1,i.2) = t then 1 else 0,fun _ j => j.elim⟩

theorem manyPairSymbolicW_eq :
    manyPairSymbolicW h lift F g₂ = manyPairField
      (fun t i => MvPolynomial.map (algebraMap K F) (streamDirectionSymbol h lift K t i))
      (fun t j => MvPolynomial.map (algebraMap K F) (manyPairAxes h g₂ t j)) := by
  have sel {R S : Type} [Semiring R] [Semiring S] (φ : R →+* S) (a b : Fin d) (p : R) :
      φ (if a = b then p else 0) = if a = b then φ p else 0 := by
    split <;> simp
  funext l j
  rcases j with ⟨_,_|(_|⟨i,r⟩|⟨⟨i,j⟩,r⟩)⟩
  · simp [manyPairField,manyPairAxes,frameManyW,manyPairSymbolicW]
  · simp [manyPairField,manyPairAxes,frameManyW,manyPairSymbolicW]
  · fin_cases r <;>
      simp [manyPairField,manyPairAxes,frameManyW,manyPairSymbolicW,map_ofNat,sel,mul_ite,mul_add,Finset.sum_add_distrib] <;>
      ring
  · exact Empty.elim j

#print axioms manyPairSymbolicW_eq
end
end Q484.JointCrystal
