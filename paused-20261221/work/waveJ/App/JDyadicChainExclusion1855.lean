import JRoundedChainExclusion1826
import JRoundedChainPrice1815
namespace Q484.Spectral
open Q484.Unnumbered20 Real Q484.Tensor Q484.OneEquation Q484.Perimeter Filter Topology
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

theorem dyadicChainExclusion1855 (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25)
    (U ratio : ℕ → ℝ) (cap : ℝ) (hu : Tendsto U atTop atTop)
    (hr : Tendsto (fun i => ratio i * U i ^ 101) atTop (𝓝 0))
    (K c₀ A₀ B₀ : ℝ) (hc : 0 < c₀) :
    ∀ᶠ i in atTop, ∀
    {J : Type} [Fintype J] [Nonempty J] (s d t L b : ℕ)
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
    (x : ChainSites s → ℝ × ℝ) (n mJ : ℕ) (bound τ γ : ℝ) (hb : 0 ≤ bound)
    (hL : L ≤ 2^n) (hJ : Fintype.card J ≤ 2^mJ) (hu1 : 1 ≤ U i) (hn : (n:ℝ) ≤ A₀*U i) (hmJ : (mJ:ℝ) ≤ B₀*U i)
    (ha : ∀ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f → f.cost (ChainSites s) x (fun i => i ∈ (Set.univ : Set (ChainSites s)) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) ≤ 2),
    let p : J → ChainEntries s d t → Polynomial GaussianInt := fun v => weightedChain (c v) (M v) (left v) (right v)
    let Z := fun j => dyadicTrunc (gaussianSupport L (∑ v, p v j)) (gaussianRealCoeff L (∑ v, p v j)) b
    let V : (Fin (2*L+1) × Bool) × J → SiteTensor s d t := fun k =>
      let z := laurentNodes L k.1.1
      let g := if k.1.2 then gaussianPlus else gaussianMinus
      chainOutput (fun u i => (M k.2 u i).map (gaussianEval g (m k.2) z))
        ((right k.2).map (gaussianEval g (r k.2) z))
        ((left k.2).map (gaussianEval g (l k.2) z))
    (∀ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f → ∀ k, f.cost (ChainSites s) x (siteBasis s d t) (V k) ≤ bound) →
    ∀ {I T : Type} [Fintype I] [Fintype T] [Nontrivial (ChainSites s)]
    (support : I → Set (ChainSites s)) (B : I → Type) [∀ j, Fintype (B j)]
    (hpos : ∀ j, 0 < Fintype.card (B j)) (hs : ∀ j, (support j).Nonempty)
    (read : ∀ j, siteBasis s d t j ≃ (∀ k, j ∈ support k → B k))
    (hp : Function.Injective x) (inc : ChainSites s ↪ T) (y : T → ℝ × ℝ)
    (hy : ∀ j, y (inc j) = x j)
    (G : (∀ j, siteBasis s d t j) → ℝ) (q : ℕ)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ))
    (hq : 0 < q) (hγ : γ ∈ Set.Icc (0 : ℝ) (1/2))
    (tree : TreeSpan y Set.univ (1+2*γ)),
    let R := fun z => Z ((groupLegs s d t).symm z)
    let Y := originalIndicator support B (siteBasis s d t) read
    let ρ := log (1+3*(frob (Y-R-G) / frob Y)) / log 2 + (b : ℝ) / (b + (q : ℝ))
    let w := ∑ j, (log (Fintype.card (B j)) / log 2) * Q484.Tensor.δ (x '' support j)
    let A := siteDiameter x * (log (Fintype.card (∀ j, siteBasis s d t j)) / log 2)
    ρ = ratio i → A ≤ cap * U i ^ 101 → bound ≤ w-τ*γ/2+(K+2)*U i →
      c₀ * U i ^ 60 ≤ τ*γ → False := by
  filter_upwards [chainApplication1745 extension comparison boundary U ratio cap hu hr
    (K+10*max 1 (max A₀ B₀)) c₀ hc] with i hi
  intro J _ _ s d t L b C H _ _ _ _ c M left right l m r hM hl hr' budget x n mJ bound τ γ hb hL hJ hu1 hn hmJ ha
  intro p Z V single I T _ _ _ support B _ hpos hs read hp inc y hy G q hG hq hγ tree
  intro R Y ρ w A heq hA hcost hlower
  have main := roundedChainPrice1815 extension comparison s d t L b C H c M left right l m r
    hM hl hr' budget x n mJ (U i) bound A₀ B₀ w τ γ K hb hL hJ hu1 hn hmJ hcost ha single
  have hnonneg : 0 ≤ w-τ*γ/2+((K+10*max 1 (max A₀ B₀))+2)*U i := by
    have hmul := mul_nonneg (show 0 ≤ max 1 (max A₀ B₀) from zero_le_one.trans (le_max_left _ _)) (zero_le_one.trans hu1)
    linarith only [hb,hcost,hmul]
  have matchZ : (fun z => (R z : ℂ)) = grouped s d t Z := rfl
  have hR : ∀ z, ∃ a : ℤ, R z = (a : ℝ) / 2 ^ b := by
    intro z
    unfold R Z
    exact dyadicTrunc_denominator _ _ _
  refine hi support B hpos hs (siteBasis s d t) read x hp inc y hy R G b q hR hG _ τ γ hq hnonneg hγ tree ?_ ?_ ?_ le_rfl hlower
  · rw [matchZ]
    exact main
  · unfold ρ Y at heq
    convert heq using 1 <;> congr! <;> first | rfl | apply Subsingleton.elim
  · unfold A at hA
    convert hA using 1 <;> congr! <;> first | rfl | apply Subsingleton.elim

#print axioms dyadicChainExclusion1855
end Q484.Spectral
