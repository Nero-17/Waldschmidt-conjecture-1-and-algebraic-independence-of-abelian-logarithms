import Q484.SignedFull.DirectFinalJetPderiv
import Q484.SignedFull.DirectJetPower
import Q484.SignedFull.DirectMixedJetMap
import Q484.SignedFull.DirectFinalJetField
namespace Q484.Signed.Direct
open Q484.Crystal Q484.CrystalFull Q484.JointCrystal MvPolynomial
set_option maxHeartbeats 1800000
variable {ι I J₀ C₀ F K : Type} [Field F] [NormedField K] [DecidableEq (Col I J₀)] {n : ℕ}

variable [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀] [CharZero K]

theorem finalJetPolynomial_coeff (φ : F →+* K)
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (marks : MarkIndex I J₀ → K) (B : C₀ → Matrix (Fin 2) (Fin 2) K)
    (T : ι × Fin 3 → MvPowerSeries (Fin n) K)
    (ht : ∀ i, jetInvariantAt (fun j => T (i,j)) (φ (c i))
      (fun j b => eval₂Hom φ (manyEntries marks B)
        (finalJetMatrix F curve u₀ n₀ row col χ q₀ (finalEllipticRow (label i) b) (e j))))
    (z : ι × Fin 3 → F) (hz : ∀ t, MvPowerSeries.constantCoeff (T t) = φ (z t))
    (f : MvPolynomial (ι × Fin 3) F) (k : Fin n → ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k) (aeval T (MvPolynomial.map φ f)) =
      eval₂Hom φ (manyEntries marks B) (finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c z f k) := by
  let x := Sum.elim T (fun t => MvPowerSeries.C (manyEntries marks B t))
  have hx : (fun t => MvPowerSeries.constantCoeff (x t)) = Sum.elim (φ ∘ z) (manyEntries marks B) := by
    funext t
    cases t with
    | inl t => exact hz t
    | inr t => simp [x]
  have he : aeval x (MvPolynomial.map φ (rename Sum.inl f)) = aeval T (MvPolynomial.map φ f) := by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p i hp => simp only [map_mul,rename_X,map_X,aeval_X,hp]; rfl
  rw [finalJetPolynomial_eval,← he,← hx]
  exact mixedJetPoly_power _ (fun _ : Unit => MvPolynomial.map φ (rename Sum.inl f)) x
    (finalJetField_pderiv φ curve u₀ n₀ row col χ q₀ label e c marks B T ht) () k

#print axioms finalJetPolynomial_coeff
end Q484.Signed.Direct
