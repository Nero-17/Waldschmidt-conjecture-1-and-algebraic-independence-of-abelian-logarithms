import Q484.SignedFull.DirectFinalJetMap
import Q484.SignedFull.JetTransportProductCoeff

namespace Q484.Signed.Direct
open Q484.JointCrystal Q484.Crystal Q484.CrystalFull Matrix MvPolynomial
noncomputable section
variable {I J S F K : Type} [Field F] [Field K] [Fintype (Col I J)] [DecidableEq (Col I J)]
set_option maxRecDepth 8192

def finalEllipticRow (z : I ⊕ Fin 2) (a : Fin 2) : Col I J :=
  z.elim (fun i => .log i a) (fun j => .moving a j)

def finalSourceVector (n : ℕ) (m : MarkIndex I J → K) (z : I ⊕ Fin 2)
    (j : Col I J) (a : Fin 2) : K :=
  let x := (Pi.single j 1 : Col I J → K)
  z.elim (fun i => x (.log i a) - n * x .scalar * m (.inl (i,a)))
    (fun b => x (.moving a b))

theorem finalJetMatrix_elliptic (φ : F →+* K) (curve : I → S) (u : S) (n : ℕ)
    (row col : J → I) (χ q : I → MvPolynomial (FinalParam I J S) F)
    (m : MarkIndex I J → K) (B : S → Matrix (Fin 2) (Fin 2) K)
    (z : I ⊕ Fin 2) (j : Col I J) :
    (fun a => eval₂Hom φ (manyEntries m B)
      (finalJetMatrix F curve u n row col χ q (finalEllipticRow z a) j)) =
      B (z.elim curve (fun _ => u)) *ᵥ finalSourceVector n m z j := by
  funext a
  rw [finalJetMatrix_map_entry]
  cases z <;> rfl

theorem finalJetMatrix_invariant {K : Type} [NormedField K] [IsUltrametricDist K]
    (φ : F →+* K) (curve : I → S) (u : S) (n : ℕ)
    (row col : J → I) (χ q : I → MvPolynomial (FinalParam I J S) F)
    (m : MarkIndex I J → K) (B : S → Matrix (Fin 2) (Fin 2) K)
    (z : I ⊕ Fin 2) {d : ℕ} (e : Fin d ≃ Col I J)
    {v : K} (frame : JetFrameData (Fin d) K v)
    (hB : frame.B = B (z.elim curve (fun _ => u)))
    (hξ : ∀ j, frame.ξ j = finalSourceVector n m z (e j))
    (T : Fin 3 → MvPowerSeries (Fin d) K) (c : K) :
    jetInvariantAt T c (fun j a => eval₂Hom φ (manyEntries m B)
      (finalJetMatrix F curve u n row col χ q (finalEllipticRow z a) (e j))) ↔
    jetInvariantAt T c (fun j => frame.B *ᵥ frame.ξ j) := by
  have he : (fun j a => eval₂Hom φ (manyEntries m B)
      (finalJetMatrix F curve u n row col χ q (finalEllipticRow z a) (e j))) =
      fun j => frame.B *ᵥ frame.ξ j := by
    funext j
    rw [hB,hξ]
    exact finalJetMatrix_elliptic φ curve u n row col χ q m B z (e j)
  rw [he]

#print axioms finalJetMatrix_invariant
end
end Q484.Signed.Direct
