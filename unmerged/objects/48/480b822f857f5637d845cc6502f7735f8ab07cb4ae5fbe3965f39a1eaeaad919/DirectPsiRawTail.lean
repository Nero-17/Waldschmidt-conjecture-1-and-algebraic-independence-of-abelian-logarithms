import Q484.HeightFull.MarkedPsiGaussAt
import Q484.HeightFull.MarkedJetTotalTail
import Q484.HeightFull.ChosenPsiJet
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Mixed Q484.Readout Q484.PositiveSection Q484.Crystal MvPolynomial
open scoped Classical
set_option maxHeartbeats 2000000
variable {F K A I J T : Type} [Field F] [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Fintype A] {d : ℕ} [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
theorem psiRawTail (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (e : Fin d ≃ Col I J) (row col : J → I)
    (W : Col I J → A → MvPolynomial A F) (x : A → F)
    (terms : ℕ → Finset T) (q : ℕ → T → MvPolynomial A F)
    (index : ∀ h, T → Fin h → MarkParam I J) (k : Fin d → ℕ)
    (c : I → F) (σ : F →+* K) (z : MarkParam I J → K) (a : F)
    (J₀ E : ℕ) (D : ℕ → ℕ) (G B r recv gain P : ℝ)
    (hk : (∑ i,k i) ≤ J₀) (hd : ∀ n, ∀ t ∈ terms n, (q n t).totalDegree ≤ D n)
    (hG : 0 ≤ G) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hg : 0 < gain) (hp : 0 ≤ P) (hm : recv ≤ P)
    (hx : ∀ i, ‖σ (x i)‖ ≤ Real.exp B)
    (hz : ∀ j, ‖z (.inl j)‖ ≤ r * (2:ℝ)^(-gain))
    (hc : ∀ i, ‖σ (c i)‖ ≤ r * (2:ℝ)^(-gain))
    (hq : ∀ n, ∀ t ∈ terms n, ∀ m, ‖σ ((q n t).coeff m)‖ * r^n *
      Real.exp (D n * B + J₀ * (G + E * B + Real.log p)) ≤ (2:ℝ)^recv) :
    let W' := fun i j => ∑ t, C (shearMatrix row col z t (e i)) * MvPolynomial.map σ (W t j)
    let S := chosenPsiSeries e row col W x terms q index k
    (∀ i j, (W' i j).totalDegree ≤ E) →
    (∀ i j m, ‖(W' i j).coeff m‖ ≤ Real.exp G) →
    HasSum (fun n => eval₂Hom σ z (S.layer c n)) (σ a) →
    ‖σ a - eval z (MvPolynomial.map σ (jetCut (S.layer c) (seriesCutOrder gain P)))‖ ≤
      (2:ℝ)^(-40 * P) ∧ ‖σ a‖ ≤ (2:ℝ)^recv := by
  intro W' S he hw hsum
  have hm' : (eval z).comp (MvPolynomial.map σ) = eval₂Hom σ z := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp
  rw [← RingHom.comp_apply, hm']
  refine S.markedJetTotalTail c σ z a hg hp hm (fun _ => r) (fun _ => hr) hz hc ?_ hsum
  intro n t ht
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact markedPsiGaussAt p e row col W x (q n t) σ z k J₀ (D n) E G B (r^n)
    ((2:ℝ)^recv) hk (hd n t ht) hG hB (pow_nonneg hr _) (by positivity) hx (hq n t ht) he hw
#print axioms psiRawTail
end Q484.Signed.Direct
