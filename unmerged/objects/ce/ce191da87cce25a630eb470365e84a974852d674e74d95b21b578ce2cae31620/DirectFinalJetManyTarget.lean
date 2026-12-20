import Q484.SignedFull.DirectFinalJetProduct
import Q484.SignedFull.DirectFinalJetSignedPoint
import Q484.CrystalFull.JetManyFramesForty

namespace Q484.Signed.Direct
open Q484.Crystal Q484.CrystalFull Q484.JointCrystal MvPolynomial
open Q484.Mixed Q484.Local Q484.Smooth Q484.Arch Matrix
variable {ι I J₀ C₀ F K Y : Type} [Field F] [NormedField K] [DecidableEq (Col I J₀)] [CharZero K]
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀] [Fintype (Col I J₀)] [DecidableEq Y] {n : ℕ}
set_option maxHeartbeats 2400000

theorem finalJetMany_target (φ : F →+* K) (J : ℕ)
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀)
    (marks : MarkIndex I J₀ → K) (U : C₀ → Matrix (Fin 2) (Fin 2) K)
    (c : ι → C₀) (hc : ∀ i, c i = (label i).elim curve (fun _ => u₀))
    (A : C₀ → Polynomial F) (z : Y → ι × Fin 3 → F) (x : Y → ι × Fin 3 → K)
    (hx : ∀ y t, x y t = φ (z y t))
    (ξ : ι → Fin n → Fin 2 → K) (hξ : ∀ i j, ξ i j = finalSourceVector n₀ marks (label i) (e j))
    (Q : MvPolynomial (ι × Fin 3) F) :
    let T := fun y => jetPointFamily (x y) (fun i => φ ((A (c i)).eval 0)/2)
      (fun i j => U (c i) *ᵥ ξ i j)
    (productJet J (fun y k => finalJetPolynomial curve u₀ n₀ row col χ q₀ label e
      (fun i => (A (c i)).eval 0/2) (z y) Q k)).map (eval₂Hom φ (manyEntries marks U)) =
    productJet J (fun y k => MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
      (aeval (T y) (MvPolynomial.map φ Q))) := by
  intro T
  apply finalJetPolynomial_productJet
  · intro y i
    have he : (fun j b => eval₂Hom φ (manyEntries marks U)
        (finalJetMatrix F curve u₀ n₀ row col χ q₀ (finalEllipticRow (label i) b) (e j))) =
        fun j => U (c i) *ᵥ ξ i j := by
      funext j
      rw [hc i,hξ i j]
      exact finalJetMatrix_elliptic φ curve u₀ n₀ row col χ q₀ marks U (label i) (e j)
    rw [he,map_div₀,map_ofNat]
    exact (jetAtPoint_spec (fun b => x y (i,b)) (φ ((A (c i)).eval 0)/2)
      (fun j => U (c i) *ᵥ ξ i j)).2
  · rintro y ⟨i,b⟩
    rw [← hx]
    exact (jetAtPoint_spec (fun b => x y (i,b)) (φ ((A (c i)).eval 0)/2)
      (fun j => U (c i) *ᵥ ξ i j)).1 b

#print axioms finalJetMany_target
end Q484.Signed.Direct
