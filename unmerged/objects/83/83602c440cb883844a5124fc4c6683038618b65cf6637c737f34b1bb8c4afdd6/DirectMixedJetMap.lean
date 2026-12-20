import Q484.HeightFull.JetBaseValue
import Q484.SignedFull.DirectFinalJetPolynomial
import Q484.JointCrystal.KernelMany

namespace Q484.Signed.Direct
open Q484.Crystal Q484.Mixed Q484.Local Q484.Readout Q484.PositiveSection MvPolynomial
noncomputable section
variable {ι I J₀ C₀ F : Type} [Field F] [DecidableEq (Col I J₀)] {n : ℕ}
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀]
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (z : ι × Fin 3 → F) (f : MvPolynomial (ι × Fin 3) F)
open Q484.JointCrystal
theorem finalJetPolynomial_eval {K : Type} [Field K] (φ : F →+* K)
    (marks : MarkIndex I J₀ → K) (B : C₀ → Matrix (Fin 2) (Fin 2) K) (k : Fin n → ℕ) :
    eval₂Hom φ (manyEntries marks B)
      (finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c z f k) =
    aeval (Sum.elim (φ ∘ z) (manyEntries marks B))
      (mixedJetPoly (fun i j => MvPolynomial.map φ
        (finalJetField curve u₀ n₀ row col χ q₀ label e c i j))
        (fun _ : Unit => MvPolynomial.map φ (rename Sum.inl f)) () k) := by
  have comm (p : MvPolynomial ((ι × Fin 3) ⊕ FinalParam I J₀ C₀) F) :
      eval₂Hom φ (manyEntries marks B) (aeval (Sum.elim (MvPolynomial.C ∘ z) MvPolynomial.X) p) =
      aeval (Sum.elim (φ ∘ z) (manyEntries marks B)) (MvPolynomial.map φ p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp, map_mul, map_mul, aeval_X, map_X, aeval_X]
      cases i <;> simp
  unfold finalJetPolynomial
  rw [comm, Q484.HeightFull.mixedJetPoly_map]

#print axioms finalJetPolynomial_eval
end
end Q484.Signed.Direct
