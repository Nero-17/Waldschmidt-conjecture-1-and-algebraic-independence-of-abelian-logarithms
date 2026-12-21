import JRoundedGeodesic1812
import JActualAppProbeScale
import JActualAppRoundedCharge
import JGeodesicBound1625
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Real
open scoped Classical
set_option maxHeartbeats 1800000

theorem actualProbeGeodesic29 (extension : atg33Placement25) (comparison : atg34Comparison25) {J : Type} [Fintype J] [Nonempty J] (s d t L b : ℕ)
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
    (N : ℕ) (U bound : ℝ) (hb : 0 ≤ bound)
    (hL : L ≤ 2^N) (hJ : Fintype.card J ≤ 2^N) (hs : 0 < s) (hu : 40 ≤ U) (hsu : (s : ℝ) ≤ U) (hN : (N:ℝ) ≤ U) :
    let p : J → ChainEntries s d t → Polynomial GaussianInt := fun v => weightedChain (c v) (M v) (left v) (right v)
    let Z := fun j => dyadicTrunc (gaussianSupport L (∑ v, p v j)) (gaussianRealCoeff L (∑ v, p v j)) b
    let V : (Fin (2*L+1) × Bool) × J → SiteTensor s d t := fun k =>
      let z := laurentNodes L k.1.1
      let g := if k.1.2 then gaussianPlus else gaussianMinus
      chainOutput (fun u i => (M k.2 u i).map (gaussianEval g (m k.2) z))
        ((right k.2).map (gaussianEval g (r k.2) z))
        ((left k.2).map (gaussianEval g (l k.2) z))
    (∀ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f → ∀ k, f.cost (ChainSites s) (chainPosition s U) (siteBasis s d t) (V k) ≤ bound) →
    geodesicCostBound (chainPosition s U) (siteBasis s d t) (grouped s d t Z) (bound + 10*U) := by

  exact roundedGeodesic1812 extension comparison s d t L b C H c M left right l m r
    hM hl hr budget (chainPosition s U) N U bound hb hL hJ (by linarith) hN
    (Q484.Unnumbered20.ProbeScale29.actualProbeScale29 hs hu hsu)

#print axioms actualProbeGeodesic29
end Q484.Spectral
