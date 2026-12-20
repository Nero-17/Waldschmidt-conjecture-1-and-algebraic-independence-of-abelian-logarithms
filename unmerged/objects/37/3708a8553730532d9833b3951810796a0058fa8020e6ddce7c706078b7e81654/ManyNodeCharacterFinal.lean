import Q484.JointCrystal.ManyNodeCharacterPull
namespace Q484.JointCrystal
open Q484.Signed.Direct Q484.Crystal Q484.CrystalFull Q484.Readout Matrix MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
variable {I J S F : Type} [Field F] [Fintype (Col I J)] [DecidableEq (Col I J)]
    {d : ℕ} (h : Fin d ≃ Col I J)
    (curve : I → S) (u : S) (n : ℕ)
    (row col : J → I) (χ q : I → MvPolynomial (FinalParam I J S) F)
    (m : MarkIndex I J → ℂ) (B : S → Matrix (Fin 2) (Fin 2) ℂ) (τ : F →+* ℂ)

theorem manyNodeCharacterFinal
    (H : Fin d → Option (Fin 2) → (Fin 2 → ℂ) →ₗ[ℂ] ℂ)
    (δ : Fin d → ℂ) (ix : Fin d → Fin d) (emb : Fin d → Option (Fin 2) → Fin 2 → Fin d)
    (a : Fin d → ℤ) (l j : Fin d) :
    manyNodeAxisFlow ((manyNodeDirection h curve u n row col χ q m B τ).transpose *
      manyNodeCharacterMatrix H δ ix emb) a l j =
    (a l : ℂ) * characterDirection (H l) (δ l) (ix l) (emb l) (fun k =>
      transportedJet B curve n (fun b t => m (.inl (b,t))) (fun b => m (.inr b))
        row col (eval₂Hom τ (manyEntries m B) ∘ χ) (eval₂Hom τ (manyEntries m B) ∘ q)
        (Pi.single (h j) 1) u (h k)) := by
  rw [manyNodeCharacterPull]
  simp only [manyNodeDirection,Matrix.submatrix_apply,Matrix.map_apply,finalJetMatrix_map_entry]

#print axioms manyNodeCharacterFinal
end
end Q484.JointCrystal
