import JRoundedGeodesic1812
import JActualAppNodeCount
import JGeodesicBound1625
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Real
open scoped Classical
set_option maxHeartbeats 1800000

theorem roundedChainPrice1815 (extension : atg33Placement25) (comparison : atg34Comparison25) {J : Type} [Fintype J] [Nonempty J] (s d t L b : ℕ)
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
    (x : ChainSites s → ℝ × ℝ) (n mJ : ℕ) (U bound A B w τ γ K : ℝ) (hb : 0 ≤ bound)
    (hL : L ≤ 2^n) (hJ : Fintype.card J ≤ 2^mJ) (hu : 1 ≤ U) (hn : (n:ℝ) ≤ A*U)
    (hmJ : (mJ:ℝ) ≤ B*U) (hbudget : bound ≤ w-τ*γ/2+(K+2)*U)
    (ha : ∀ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f → f.cost (ChainSites s) x (fun i => i ∈ (Set.univ : Set (ChainSites s)) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) ≤ 2) :
    let p : J → ChainEntries s d t → Polynomial GaussianInt := fun v => weightedChain (c v) (M v) (left v) (right v)
    let Z := fun j => dyadicTrunc (gaussianSupport L (∑ v, p v j)) (gaussianRealCoeff L (∑ v, p v j)) b
    let V : (Fin (2*L+1) × Bool) × J → SiteTensor s d t := fun k =>
      let z := laurentNodes L k.1.1
      let g := if k.1.2 then gaussianPlus else gaussianMinus
      chainOutput (fun u i => (M k.2 u i).map (gaussianEval g (m k.2) z))
        ((right k.2).map (gaussianEval g (r k.2) z))
        ((left k.2).map (gaussianEval g (l k.2) z))
    (∀ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f → ∀ k, f.cost (ChainSites s) x (siteBasis s d t) (V k) ≤ bound) →
    geodesicCostBound x (siteBasis s d t) (grouped s d t Z) (w-τ*γ/2+((K+10*max 1 (max A B))+2)*U) := by


  intro p Z V single
  obtain ⟨N,hL',hJ',hu',hN,_⟩ := actualNodeCount29 hu hL hJ hn hmJ
  have h := roundedGeodesic1812 extension comparison s d t L b C H c M left right l m r
    hM hl hr budget x N (max 1 (max A B)*U) bound hb hL' hJ' hu' hN ha single
  intro T ht hg q hq
  apply (h T ht hg q hq).trans
  linarith only [hbudget]

#print axioms roundedChainPrice1815
end Q484.Spectral
