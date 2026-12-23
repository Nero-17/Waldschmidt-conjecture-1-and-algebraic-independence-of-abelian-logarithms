import JActualAppProbePrice
import JActualAppNodeSaving
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Real
open Polynomial Q484.Perimeter
open scoped Classical
set_option maxHeartbeats 2900000

theorem actualProbeSaving29 (extension : atg33Placement25) (comparison : atg34Comparison25) {J : Type} [Fintype J] [Nonempty J] (s d t L b : ℕ)
    (C H : J → Type)
    [∀ v, Fintype (C v)] [∀ v, Fintype (H v)]
    [∀ v, DecidableEq (C v)] [∀ v, DecidableEq (H v)]
    (c : J → Polynomial GaussianInt)
    (M : ∀ v, (Fin s → Fin 2) → ℕ → Matrix (C v × H v) (C v × H v) (Polynomial GaussianInt))
    (left : ∀ v, Matrix (EndIndex s d) (C v × H v) (Polynomial GaussianInt))
    (right : ∀ v, Matrix (C v × H v) (EndIndex s d) (Polynomial GaussianInt))
    (l m r : J → ℕ)
    (hM : ∀ v w i, i < s → entryDegreeLE (M v w i) (m v))
    (hl : ∀ v, entryDegreeLE (left v) (l v)) (hr : ∀ v, entryDegreeLE (right v) (r v))
    (budget : ∀ v, (c v).natDegree + t * (l v + s*m v + r v) ≤ 2*L)
    (U w : ℝ) (width h : J → ℝ) (hb : 0 ≤ w - t*((sqrt (1 + 4 * ((U^20)⁻¹)^2) - 1) / 2)/2)
    (ρ : J → ℕ)
    (V : ∀ v, Fin s → Bool → Matrix (H v) (H v) GaussianInt[X])
    (P : ∀ v, Fin s → Bool → Matrix (C v × H v) (Fin (ρ v)) GaussianInt[X])
    (D : ∀ v, Fin s → Bool → Matrix (Fin (ρ v)) (C v × H v) GaussianInt[X])
    (model : ∀ v (j : Fin s) w, M v w j.rev.val =
      polynomialStep (V v j (decide (w j.rev = 1))) (P v j (decide (w j.rev = 1)))
        (D v j (decide (w j.rev = 1))))
    (localCost : ∀ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f → ∀ v (j : Fin s) (W : Bool → Matrix (H v) (H v) ℂ)
      (A B : Matrix (C v × H v) (C v × H v) ℂ), A.rank ≤ ρ v → B.rank ≤ ρ v →
      f.cost (Bool × Bool) (fun i => extendedPosition s U (stepSite j i))
        (correctionTarget (C v) (H v)) (actualStep W A B) ≤ edgeExpense s (stationAbscissa s U) U (width v) (h v) j.rev.val)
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
    let p : J → ChainEntries s d t → Polynomial GaussianInt := fun v => weightedChain (c v) (M v) (left v) (right v)
    let Z := fun j => dyadicTrunc (gaussianSupport L (∑ v, p v j)) (gaussianRealCoeff L (∑ v, p v j)) b
    geodesicCostBound (chainPosition s U) (siteBasis s d t) (grouped s d t Z)
      (w-t*((sqrt (1 + 4 * ((U^20)⁻¹)^2) - 1) / 2)/2+((0+10*max 1 (max A B))+2)*U) := by
  exact actualProbePrice29 extension comparison s d t L b C H c M left right l m r
    hM hl hr budget U (fun v => edgeExpense s (stationAbscissa s U) U (width v) (h v))
    w ((sqrt (1 + 4 * ((U^20)⁻¹)^2) - 1) / 2) hb ρ V P D model localCost
    hs hu hsu width h hc hh (fun _ => rfl)
    (fun v => actualNodeSaving29 (s := s) (t := t) (U := U) (c := width v)
      (h := h v) (data := data v) (w := w) hs (by linarith) hsu
      (hdim v) (hgap v) (hideal v))
    n mJ A B hL hJ hn hmJ

#print axioms actualProbeSaving29
end Q484.Spectral
