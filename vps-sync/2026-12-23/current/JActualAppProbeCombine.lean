import JActualAppProbeEdge
import JActualAppProbeSaving
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Real
open Polynomial Q484.Perimeter
open scoped Classical
set_option maxHeartbeats 2900000

theorem actualProbeCombine29 (extension : atg33Placement25) (comparison : atg34Comparison25) {J : Type} [Fintype J] [Nonempty J] (s d t L b : ℕ)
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
    let p : J → ChainEntries s d t → Polynomial GaussianInt := fun v => weightedChain (c v) (M v) (left v) (right v)
    let Z := fun j => dyadicTrunc (gaussianSupport L (∑ v, p v j)) (gaussianRealCoeff L (∑ v, p v j)) b
    geodesicCostBound (chainPosition s U) (siteBasis s d t) (grouped s d t Z)
      (w-t*((sqrt (1 + 4 * ((U^20)⁻¹)^2) - 1) / 2)/2+((0+10*max 1 (max A B))+2)*U) := by
  have cardBound : ∀ (k : ℕ) (u : ℝ), log (k : ℝ) / log 2 ≤ u →
      0 ≤ u ∧ (k : ℝ) ≤ exp (u * log 2) := by
    intro k u hk
    have htwo : 0 < log 2 := log_pos (by norm_num)
    by_cases hz : k = 0
    · subst k
      simp only [Nat.cast_zero, log_zero, zero_div] at hk
      exact ⟨hk, by simpa using (exp_pos (u * log 2)).le⟩
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    exact ⟨(div_nonneg (log_nonneg hk1) htwo.le).trans hk,
      (log_le_iff_le_exp (zero_lt_one.trans_le hk1)).mp ((div_le_iff₀ htwo).mp hk)⟩
  refine actualProbeSaving29 extension comparison s d t L b C H c M left right l m r
    hM hl hr budget U w width h hb ρ V P D model ?_ hs hu hsu hc hh data hdim hgap
    hideal n mJ A B hL hJ hn hmJ
  intro f hf v j W A₀ B₀ hA hB
  obtain ⟨hc₀, hcard⟩ := cardBound _ _ (hc v)
  obtain ⟨hh₀, haux⟩ := cardBound _ _ (hh v)
  exact actualProbeEdge29 (C := C v) (H := H v) f hf hs hu hsu j (width v) (h v)
    hc₀ (hwidth v) hh₀ hcard haux W A₀ B₀
    ((Nat.cast_le.mpr hA).trans (hρ v)) ((Nat.cast_le.mpr hB).trans (hρ v))

#print axioms actualProbeCombine29
end Q484.Spectral
