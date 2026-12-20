import Q484.SignedFull.DirectFinalJetMap
import Q484.MixedFull.TorusJetPolynomial

namespace Q484.Signed.Direct
open Q484.Crystal Q484.JointCrystal Q484.Mixed MvPolynomial
noncomputable section
variable {I J S F K : Type} [Field F] [Field K] [Fintype J] [Fintype (Col I J)]
    [DecidableEq (Col I J)] {n : ℕ}
    (curve : I → S) (u₀ : S) (n₀ : ℕ) (row col : J → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J S) F)
    (e : Fin n ≃ Col I J) (a : J → ℤ)

def finalJetTorusWeight (i : Fin n) : MvPolynomial (FinalParam I J S) F :=
  ∑ t, C (a t : F) * finalJetMatrix F curve u₀ n₀ row col χ q₀ (.center t) (e i)

theorem finalJetTorusWeight_eval (σ : F →+* K) (m : MarkIndex I J → K)
    (B : S → Matrix (Fin 2) (Fin 2) K) (i : Fin n) :
    let φ := eval₂Hom σ (manyEntries m B)
    φ (finalJetTorusWeight curve u₀ n₀ row col χ q₀ e a i) =
      ∑ t, (a t : K) * ((Pi.single (e i) 1 : Col I J → K) (.center t) -
        φ (χ (col t)) * (Pi.single (e i) 1 : Col I J → K) (.log (row t) 0) +
        φ (q₀ (col t)) * (Pi.single (e i) 1 : Col I J → K) (.log (row t) 1) -
        n₀ * (Pi.single (e i) 1 : Col I J → K) .scalar * m (.inr t)) := by
  intro φ
  unfold finalJetTorusWeight φ
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul,finalJetMatrix_map_entry]
  simp [transportedJet]

#print axioms finalJetTorusWeight_eval
end
end Q484.Signed.Direct
