import JActualAppWeightedZ
import JActualAppWeightedCost
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Real
open scoped Classical
set_option maxHeartbeats 1800000

theorem actualRoundedCharge29 {J : Type} [Fintype J] [Nonempty J] (s d t L b : ℕ)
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
    (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (x : ChainSites s → ℝ × ℝ) (N : ℕ) (U bound : ℝ) (hb : 0 ≤ bound)
    (hL : L ≤ 2^N) (hJ : Fintype.card J ≤ 2^N) (hu : 1 ≤ U) (hN : (N:ℝ) ≤ U)
    (ha : f.cost (ChainSites s) x (fun i => i ∈ (Set.univ : Set (ChainSites s)) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) ≤ 2) :
    let p : J → ChainEntries s d t → Polynomial GaussianInt := fun v => weightedChain (c v) (M v) (left v) (right v)
    let Z := fun j => dyadicTrunc (gaussianSupport L (∑ v, p v j)) (gaussianRealCoeff L (∑ v, p v j)) b
    let V : (Fin (2*L+1) × Bool) × J → SiteTensor s d t := fun k =>
      let z := laurentNodes L k.1.1
      let g := if k.1.2 then gaussianPlus else gaussianMinus
      chainOutput (fun u i => (M k.2 u i).map (gaussianEval g (m k.2) z))
        ((right k.2).map (gaussianEval g (r k.2) z))
        ((left k.2).map (gaussianEval g (l k.2) z))
    (∀ k, f.cost (ChainSites s) x (siteBasis s d t) (V k) ≤ bound) →
    f.cost (ChainSites s) x (siteBasis s d t) (grouped s d t Z) ≤ bound + 10*U := by
  intro p Z V single
  obtain ⟨w,hw⟩ := actualWeightedZ29 s d t L b C H c M left right l m r hM hl hr budget
  let coeff : (Fin (2*L+1) × Bool) × J → ℂ := fun k =>
    let z := laurentNodes L k.1.1
    let g := if k.1.2 then gaussianPlus else gaussianMinus
    (w k.1.1 / 2) * (gaussianEval g L z (c k.2) * z ^ (t*(l k.2+s*m k.2+r k.2)))
  have expand : grouped s d t Z = ∑ k, coeff k • V k := by
    refine hw.trans (Finset.sum_congr rfl fun k _ => ?_)
    exact smul_smul _ _ _
  have net := targetGeometry completeOrdinaryTargetsN6 (fun _ ht => ht.1)
  obtain ⟨Q,a,hn⟩ := net.normal f hf (ChainSites s) x
  have hscale := hn.selector (vJ := f.cost (ChainSites s) x
    (fun i => i ∈ (Set.univ : Set (ChainSites s)) → ZMod 2) (fullDiagonal Set.univ (ZMod 2))) rfl
  refine (actualWeightedCost29 f hf x (siteBasis s d t) (grouped s d t Z) coeff V expand bound hb single).trans ?_
  exact add_le_add le_rfl (actualWeightedCount29 hL hJ (hscale ▸ hn.nonneg) ha hu hN)

#print axioms actualRoundedCharge29
end Q484.Spectral
