import JActualAppProbeSteps
import JActualAppProbeLast
import Q484.Spectral.LastGeometry

namespace Q484.Spectral
open Q484.Tensor Q484.Unnumbered20 Real Polynomial
open scoped Classical
set_option maxHeartbeats 2300000

theorem actualProbeSingle29 {J : Type} (s d t L : ℕ) (U : ℝ)
    (C H : J → Type) [∀ v, Fintype (C v)] [∀ v, Fintype (H v)]
    [∀ v, DecidableEq (C v)] [∀ v, DecidableEq (H v)]
    (M : ∀ v, (Fin s → Fin 2) → ℕ → Matrix (C v × H v) (C v × H v) (Polynomial GaussianInt))
    (left : ∀ v, Matrix (EndIndex s d) (C v × H v) (Polynomial GaussianInt))
    (right : ∀ v, Matrix (C v × H v) (EndIndex s d) (Polynomial GaussianInt))
    (l m r : J → ℕ) (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (cost : J → ℕ → ℝ) (w γ : ℝ) (hb : 0 ≤ w - t*γ/2)
    (ρ : J → ℕ)
    (V : ∀ v, Fin s → Bool → Matrix (H v) (H v) GaussianInt[X])
    (P : ∀ v, Fin s → Bool → Matrix (C v × H v) (Fin (ρ v)) GaussianInt[X])
    (D : ∀ v, Fin s → Bool → Matrix (Fin (ρ v)) (C v × H v) GaussianInt[X])
    (model : ∀ v (j : Fin s) w, M v w j.rev.val =
      polynomialStep (V v j (decide (w j.rev = 1))) (P v j (decide (w j.rev = 1)))
        (D v j (decide (w j.rev = 1))))
    (localCost : ∀ v (j : Fin s) (W : Bool → Matrix (H v) (H v) ℂ)
      (A B : Matrix (C v × H v) (C v × H v) ℂ), A.rank ≤ ρ v → B.rank ≤ ρ v →
      f.cost (Bool × Bool) (fun i => extendedPosition s U (stepSite j i))
        (correctionTarget (C v) (H v)) (actualStep W A B) ≤ cost v j.rev.val)
    (hs : 0 < s) (hu : 40 ≤ U) (hsu : (s:ℝ) ≤ U)
    (c h : J → ℝ) (hc : ∀ v, log (Fintype.card (C v)) / log 2 ≤ c v)
    (hh : ∀ v, log (Fintype.card (H v)) / log 2 ≤ h v)
    (he : ∀ v, cost v s = edgeExpense s (stationAbscissa s U) U (c v) (h v) s)
    (saving : ∀ v, (t : ℝ)*((∑ i : Fin (s+1), cost v i.val) + γ/2) ≤ w) :
    let K := (Fin (2*L+1) × Bool) × J
    let ev := fun (k : K) n => gaussianEval (if k.1.2 then gaussianPlus else gaussianMinus)
      n (laurentNodes L k.1.1)
    let T := fun (k : K) u i => (M k.2 u i).map (ev k (m k.2))
    let R := fun (k : K) => (right k.2).map (ev k (r k.2))
    let B := fun (k : K) => (left k.2).map (ev k (l k.2))
    ∀ k : K, f.cost (ChainSites s) (chainPosition s U) (siteBasis s d t)
      (chainOutput (T k) (R k) (B k)) ≤ w - t*γ/2 := by
  intro K ev T R B
  obtain ⟨Q, a, hn, applyLast⟩ := actualProbeSteps29 s d t L U C H M left right
    l m r f hf cost w γ hb ρ V P D model localCost saving
  obtain ⟨dc,dh,hp,hl⟩ := lastGeometry hs hu hsu
  apply applyLast
  intro ha k
  rw [he k.2]
  exact actualProbeLast29 f hf hs (stationAbscissa s U) U (c k.2) (h k.2) hn ha
    (T k) (R k) (B k) (hc k.2) (hh k.2) hp hl
    ((f.short _ _).trans_eq dc) ((f.short _ _).trans_eq dh)

#print axioms actualProbeSingle29
end Q484.Spectral
