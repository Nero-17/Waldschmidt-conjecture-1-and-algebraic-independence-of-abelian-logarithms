import Q484.SignedFull.DirectFinalJetCoeff
import Q484.MixedFull.ProductJet

namespace Q484.Signed.Direct
open Q484.Crystal Q484.CrystalFull Q484.JointCrystal MvPolynomial
open Q484.Mixed Q484.Local Q484.Smooth Q484.Arch
set_option maxHeartbeats 1800000
variable {G : Type} [DecidableEq G] {n : ℕ}

theorem productJet_map_eq {R S : Type} [Semiring R] [Semiring S]
    (ψ : R →+* S) (J : ℕ) (a : G → (Fin n → ℕ) → R) (b : G → (Fin n → ℕ) → S)
    (h : ∀ y k, b y k = ψ (a y k)) :
    (productJet J a).map ψ = productJet J b := by
  ext i j
  simp only [Matrix.map_apply, productJet, shiftedJet, Matrix.of_apply]
  split
  · exact (h _ _).symm
  · exact map_zero ψ

variable {ι I J₀ C₀ F K : Type} [Field F] [NormedField K] [DecidableEq (Col I J₀)]
variable [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀] [CharZero K]

theorem finalJetPolynomial_productJet (φ : F →+* K) (J : ℕ)
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (marks : MarkIndex I J₀ → K) (B : C₀ → Matrix (Fin 2) (Fin 2) K)
    (T : G → ι × Fin 3 → MvPowerSeries (Fin n) K)
    (ht : ∀ y i, jetInvariantAt (fun j => T y (i,j)) (φ (c i))
      (fun j b => eval₂Hom φ (manyEntries marks B)
        (finalJetMatrix F curve u₀ n₀ row col χ q₀ (finalEllipticRow (label i) b) (e j))))
    (z : G → ι × Fin 3 → F) (hz : ∀ y t, MvPowerSeries.constantCoeff (T y t) = φ (z y t))
    (f : MvPolynomial (ι × Fin 3) F) :
    (productJet J (fun y k => finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c (z y) f k)).map
      (eval₂Hom φ (manyEntries marks B)) =
    productJet J (fun y k => MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
      (aeval (T y) (MvPolynomial.map φ f))) := by
  apply productJet_map_eq
  intro y k
  exact finalJetPolynomial_coeff φ curve u₀ n₀ row col χ q₀ label e c marks B (T y)
    (ht y) (z y) (hz y) f k

#print axioms finalJetPolynomial_productJet
end Q484.Signed.Direct
