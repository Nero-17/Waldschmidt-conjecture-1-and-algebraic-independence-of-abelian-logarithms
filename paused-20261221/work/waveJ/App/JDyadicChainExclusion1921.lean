import JDyadicChainExclusion1855
import JDyadicShared1919
import JRoundedChainPrice1815
namespace Q484.Spectral
open Q484.Unnumbered20 Real Q484.Tensor Q484.OneEquation Q484.Perimeter Filter Topology
open scoped Classical
open Q484.Crystal.NeroFirstCopy
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

theorem dyadicChainExclusion1921 (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25)
    (S₀ J₀ : ℕ → Type) [∀ i, Fintype (S₀ i)] [∀ i, Fintype (J₀ i)]
    (support : ∀ i, J₀ i → Set (S₀ i))
    (A : ∀ i, J₀ i → Type) [∀ i j, Fintype (A i j)]
    (haCard : ∀ᶠ i in atTop, ∀ j, 0 < Fintype.card (A i j))
    (B : ∀ i, S₀ i → Type) [∀ i j, Fintype (B i j)]
    (read : ∀ i j, B i j ≃ (∀ k, j ∈ support i k → A i k))
    (G : ∀ i, (∀ j, B i j) → ℝ) (Z : ∀ i, EuclideanSpace ℂ ((∀ j, B i j)))
    (s : ∀ i, (∀ j, B i j) → Finset ℤ) (c : ∀ i, (∀ j, B i j) → ℤ → ℤ)
    (U D δ η : ℕ → ℝ) (b : ℕ → ℕ) (a cap K c₀ A₀ B₀ : ℝ) (hc : 0 < c₀)
    (hu : Tendsto U atTop atTop)
    (ht : ∀ᶠ i in atTop, ‖realToArray ((originalIndicator (support i) (A i) (B i) (read i))) - realToArray (G i) - Z i‖ ≤ δ i)
    (hl : ∀ᶠ i in atTop, ‖Z i - realToArray (fun j => ∑ k ∈ s i j,
      (c i j k : ℝ) * (2 : ℝ) ^ k)‖ ≤ η i)
    (he : ∀ᶠ i in atTop, δ i + η i +
      sqrt ((∑ j, (∑ k ∈ s i j, |(c i j k : ℝ)|) ^ 2) /
        ((2 : ℝ) ^ (b i + 1)) ^ 2) ≤ (2 : ℝ) ^ (-(U i ^ 350)))
    (hb : ∀ᶠ i in atTop, 0 < b i)
    (ha : 0 < a) (hD : ∀ᶠ i in atTop, 1 < D i)
    (hscale : Tendsto (fun i => log (U i) / log (D i)) atTop (𝓝 0)) :
    let q := fun i => ⌈(b i : ℝ) * D i ^ (a / 2)⌉₊
    let R := fun i j => dyadicTrunc (s i j) (c i j) (b i)
    let ratio := fun i => log (1 + 3 * (frob ((originalIndicator (support i) (A i) (B i) (read i)) - R i - G i) / frob ((originalIndicator (support i) (A i) (B i) (read i))))) / log 2 +
      (b i : ℝ) / (b i + (q i : ℝ))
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
  intro q R ratio
  have h := dyadicShared1919 S₀ J₀ support A haCard B read G Z s c U D δ η b a
    hu ht hl he hb ha hD hscale
  exact dyadicChainExclusion1855 extension comparison boundary U ratio cap hu h.2.1
    K c₀ A₀ B₀ hc

#print axioms dyadicChainExclusion1921
end Q484.Spectral
