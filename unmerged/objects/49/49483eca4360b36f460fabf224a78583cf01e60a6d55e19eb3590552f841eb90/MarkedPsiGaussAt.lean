import Q484.HeightFull.MarkedPsiGauss
namespace Q484.HeightGrid
open Q484.Mixed Q484.Readout Q484.PositiveSection Q484.Crystal MvPolynomial
open scoped Classical
set_option maxHeartbeats 1600000
variable {F K A I J : Type} [Field F] [NontriviallyNormedField K] [IsUltrametricDist K]
    [Fintype A] {d : ℕ} [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem markedPsiGaussAt (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (e : Fin d ≃ Col I J) (row col : J → I)
    (W : Col I J → A → MvPolynomial A F) (x : A → F) (q : MvPolynomial A F)
    (σ : F →+* K) (z : MarkParam I J → K) (k : Fin d → ℕ)
    (J₀ D E : ℕ) (G B r M : ℝ)
    (hk : (∑ i,k i) ≤ J₀) (hd : q.totalDegree ≤ D)
    (hG : 0 ≤ G) (hB : 0 ≤ B) (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hx : ∀ i, ‖σ (x i)‖ ≤ Real.exp B)
    (hq : ∀ m, ‖σ (q.coeff m)‖ * r * Real.exp (D * B + J₀ * (G + E * B + Real.log p)) ≤ M) :
    let W' := fun i j => ∑ t, C (shearMatrix row col z t (e i)) * MvPolynomial.map σ (W t j)
    (∀ i j, (W' i j).totalDegree ≤ E) →
    (∀ i j m, ‖(W' i j).coeff m‖ ≤ Real.exp G) →
    ‖eval₂Hom σ z (chosenMarkedJet e row col W q x k)‖ * r ≤ M := by
  intro W' he hw
  rw [chosenMarkedJet_eval]
  have hd' : (MvPolynomial.map σ q).totalDegree ≤ D := by
    unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro m hm
    rw [mem_support_iff,coeff_map] at hm
    exact (le_totalDegree (mem_support_iff.mpr (fun h => hm (by rw [h,map_zero])))).trans hd
  exact markedPsiGauss p W' (σ ∘ x) (MvPolynomial.map σ q) k J₀ D E G B r M hk hd' he
    hG hB hr hM hw hx (by intro m; rw [coeff_map]; exact hq m)
#print axioms markedPsiGaussAt
end Q484.HeightGrid
