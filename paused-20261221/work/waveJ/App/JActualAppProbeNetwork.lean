import JActualAppProbeCombine
import Q484.Spectral.PolynomialStepDegree
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Real
open Polynomial Q484.Perimeter
open scoped Classical
set_option maxHeartbeats 2900000

theorem actualProbeNetwork29 (extension : atg33Placement25) (comparison : atg34Comparison25) {J : Type} [Fintype J] [Nonempty J] (s d t L b : ℕ)
    (C H : J → Type)
    [∀ v, Fintype (C v)] [∀ v, Fintype (H v)]
    [∀ v, DecidableEq (C v)] [∀ v, DecidableEq (H v)]
    (c : J → Polynomial GaussianInt)
    (left : ∀ v, Matrix (EndIndex s d) (C v × H v) (Polynomial GaussianInt))
    (right : ∀ v, Matrix (C v × H v) (EndIndex s d) (Polynomial GaussianInt))
    (l m r : J → ℕ)
    (hl : ∀ v, entryDegreeLE (left v) (l v)) (hr : ∀ v, entryDegreeLE (right v) (r v))
    (budget : ∀ v, (c v).natDegree + t * (l v + s*m v + r v) ≤ 2*L)
    (U w : ℝ) (width h : J → ℝ) (hb : 0 ≤ w - t*((sqrt (1 + 4 * ((U^20)⁻¹)^2) - 1) / 2)/2)
    (ρ : J → ℕ)
    (V : ∀ v, Fin s → Bool → Matrix (H v) (H v) GaussianInt[X])
    (P : ∀ v, Fin s → Bool → Matrix (C v × H v) (Fin (ρ v)) GaussianInt[X])
    (D : ∀ v, Fin s → Bool → Matrix (Fin (ρ v)) (C v × H v) GaussianInt[X])
    (aV aP aD : J → ℕ)
    (hV : ∀ v j b, entryDegreeLE (V v j b) (aV v))
    (hP : ∀ v j b, entryDegreeLE (P v j b) (aP v))
    (hD : ∀ v j b, entryDegreeLE (D v j b) (aD v))
    (hm : ∀ v, max (aV v) (aP v + aD v) ≤ m v)
    (hρ : ∀ v, (ρ v : ℝ) ≤ (Fintype.card (C v) : ℝ) * Fintype.card (H v) * (U^500)⁻¹)
    (hwidth : ∀ v, width v ≤ U)
    (hs : 0 < s) (hu : 40 ≤ U) (hsu : (s:ℝ) ≤ U)
    (hc : ∀ v, log (Fintype.card (C v)) / log 2 ≤ width v)
    (hh : ∀ v, log (Fintype.card (H v)) / log 2 ≤ h v)
    (data : J → ℝ)
    (hdim : ∀ v, width v + h v ≤ (s : ℝ) + data v + (U^100)⁻¹)
    (hgap : ∀ v, 1 ≤ (s : ℝ) - 2 * h v)
    (hideal : ∀ v, (t : ℝ) * ((∑ i ∈ Finset.range s,
      idealStation (U^20)⁻¹ (stationAbscissa s U (i+1))) + data v) ≤ w)
    (n mJ : ℕ) (A B : ℝ)
    (hL : L ≤ 2^n) (hJ : Fintype.card J ≤ 2^mJ)
    (hn : (n:ℝ) ≤ A*U) (hmJ : (mJ:ℝ) ≤ B*U) :
    let M := fun (v : J) (bits : Fin s → Fin 2) (i : ℕ) =>
      if hi : i < s then
        let j := (⟨i,hi⟩ : Fin s).rev
        let bit := decide (bits ⟨i,hi⟩ = 1)
        polynomialStep (V v j bit) (P v j bit) (D v j bit)
      else 0
    let p : J → ChainEntries s d t → Polynomial GaussianInt := fun v => weightedChain (c v) (M v) (left v) (right v)
    let Z := fun j => dyadicTrunc (gaussianSupport L (∑ v, p v j)) (gaussianRealCoeff L (∑ v, p v j)) b
    geodesicCostBound (chainPosition s U) (siteBasis s d t) (grouped s d t Z)
      (w-t*((sqrt (1 + 4 * ((U^20)⁻¹)^2) - 1) / 2)/2+((0+10*max 1 (max A B))+2)*U) := by
  intro M
  have hM (v : J) (bits : Fin s → Fin 2) (i : ℕ) (hi : i < s) :
      entryDegreeLE (M v bits i) (m v) := by
    simp only [M, dif_pos hi]
    intro u z
    exact (polynomialStep_degree (hV v _ _) (hP v _ _) (hD v _ _) u z).trans (hm v)
  have model (v : J) (j : Fin s) (bits : Fin s → Fin 2) :
      M v bits j.rev.val = polynomialStep (V v j (decide (bits j.rev = 1)))
        (P v j (decide (bits j.rev = 1))) (D v j (decide (bits j.rev = 1))) := by
    dsimp only [M]
    rw [dif_pos j.rev.isLt]
    have hj : (⟨j.rev.val,j.rev.isLt⟩ : Fin s).rev = j := Fin.rev_rev j
    rw [hj]
  exact actualProbeCombine29 extension comparison s d t L b C H c M left right l m r
    hM hl hr budget U w width h hb ρ V P D model hρ hwidth hs hu hsu hc hh data
    hdim hgap hideal n mJ A B hL hJ hn hmJ

#print axioms actualProbeNetwork29
end Q484.Spectral

