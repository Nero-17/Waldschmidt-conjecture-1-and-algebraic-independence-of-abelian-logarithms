import Q484.SignedFull.DirectFinalJetField
namespace Q484.Signed.Direct
open Q484.Crystal Q484.CrystalFull Q484.JointCrystal MvPolynomial
set_option maxHeartbeats 1800000
variable {ι I J₀ C₀ F K : Type} [Field F] [NormedField K] [DecidableEq (Col I J₀)] {n : ℕ}

theorem finalJetField_pderiv (φ : F →+* K)
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (marks : MarkIndex I J₀ → K) (B : C₀ → Matrix (Fin 2) (Fin 2) K)
    (T : ι × Fin 3 → MvPowerSeries (Fin n) K)
    (ht : ∀ i, jetInvariantAt (fun j => T (i,j)) (φ (c i))
      (fun j b => eval₂Hom φ (manyEntries marks B)
        (finalJetMatrix F curve u₀ n₀ row col χ q₀ (finalEllipticRow (label i) b) (e j)))) :
    let x := Sum.elim T (fun t => MvPowerSeries.C (manyEntries marks B t))
    ∀ j t, aeval x (MvPolynomial.map φ (finalJetField curve u₀ n₀ row col χ q₀ label e c j t)) =
      MvPowerSeries.pderiv j (x t) := by
  intro x
  have ev (P : MvPolynomial (FinalParam I J₀ C₀) F) :
      aeval x (MvPolynomial.map φ (rename Sum.inr P)) =
        MvPowerSeries.C (eval₂Hom φ (manyEntries marks B) P) := by
    induction P using MvPolynomial.induction_on with
    | C a => simp [aeval_C] <;> rfl
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p i hp =>
      simp only [map_mul,rename_X,map_X,aeval_X,hp,eval₂Hom_X]
      rfl
  intro j t
  rcases t with ⟨i,b⟩ | t
  · fin_cases b <;> simp only [finalJetField,↓reduceIte, map_mul,map_add,map_sub,map_pow,map_C,map_X,aeval_X,aeval_C,ev,map_ofNat] <;> norm_num only [Fin.reduceEq, ↓reduceIte, map_mul,map_add,map_sub,map_pow,map_C,map_X,aeval_X,aeval_C,ev,map_ofNat]
    · exact ((ht i).1 j).symm
    · exact ((ht i).2.1 j).symm
    · exact ((ht i).2.2 j).symm
  · simp [finalJetField,x,MvPowerSeries.pderiv_C]

#print axioms finalJetField_pderiv
end Q484.Signed.Direct


