import Q484.SignedFull.DirectFinalJetMap
namespace Q484.Signed.Direct
open Q484.JointCrystal Q484.Crystal Q484.CrystalFull Q484.Criterion Matrix MvPolynomial
noncomputable section
variable {I J S F : Type} [Field F] [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem finalJetMatrix_det {K : Type} [Field K] (φ : F →+* K)
    (curve : I → S) (u : S) (n : ℕ)
    (row col : J → I) (χ q : I → MvPolynomial (FinalParam I J S) F)
    (m : MarkIndex I J → K) (B : Matrix (Fin 2) (Fin 2) K) (hB : B.det = 1) :
    ((finalJetMatrix F curve u n row col χ q).map (eval₂Hom φ (manyEntries m (fun _ : S => B)))).det = 1 := by
  rw [finalJetMatrix_map_single φ curve u n row col χ q m B]
  exact jetMatrix_det _ _ _ hB

theorem finalJetMatrix_sample (φ : F →+* ℂ) (curve : I → S) (u : S) (n : ℕ)
    (row col : J → I) (χ q : I → MvPolynomial (FinalParam I J S) F)
    (m a : MarkIndex I J → ℂ) (B A U : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) (f g : ℂ) :
    let T := (finalJetMatrix F curve u n row col χ q).map (eval₂Hom φ (manyEntries m (fun _ : S => B)))
    let R := (finalJetMatrix F curve u n row col χ q).map (eval₂Hom φ (manyEntries a (fun _ : S => A)))
    tensorCLM k (periodMatrix U * T)
      (polyH k (tensorPower k) T R (jetDirection I J ℂ) f g) =
      T.det ^ k • (tensorPower k (rawFrame U B (scaledMarks n (fun t j => m (.inl (t,j))) (fun t => m (.inr t)))) -
        (f / g) • tensorPower k (rawFrame U A (scaledMarks n (fun t j => a (.inl (t,j))) (fun t => a (.inr t))))) := by
  intro T R
  unfold T R
  rw [finalJetMatrix_map_single φ curve u n row col χ q m B,
    finalJetMatrix_map_single φ curve u n row col χ q a A]
  exact jet_sample_transport _ _ _ _ _ _ _ _ _ _
#print axioms finalJetMatrix_det
#print axioms finalJetMatrix_sample
end
end Q484.Signed.Direct
