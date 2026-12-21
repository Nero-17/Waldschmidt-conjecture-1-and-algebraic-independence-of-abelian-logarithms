import JNetworkExclusion1939
import JChainDiameter1943
import JActualAppStationTree
import JActualAppProbeNetwork
import JStationSaving1935
import JChainApplication1745
namespace Q484.Spectral
open Polynomial
open Q484.Unnumbered20 Q484.Criterion Real Q484.Tensor Q484.OneEquation Q484.Perimeter Filter Topology
open scoped Classical
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

theorem actualNetworkExclusion1945 (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (A B : ℝ)
    (n d t : ℕ → ℕ)
    (hd : ∀ᶠ i in atTop, 0 < d i)
    (G : ∀ i, StationStreams (n i) (d i) (t i) → ℝ) (Z : ∀ i, EuclideanSpace ℂ (StationStreams (n i) (d i) (t i)))
    (s : ∀ i, ChainEntries (n i) (d i) (t i) → Finset ℤ) (c : ∀ i, ChainEntries (n i) (d i) (t i) → ℤ → ℤ)
    (U D δ η : ℕ → ℝ) (b : ℕ → ℕ) (a : ℝ)
    (htimes : ∀ᶠ i in atTop, (t i : ℝ) = U i ^ 100)
    (hu : Tendsto U atTop atTop)
    (ht : ∀ᶠ i in atTop, ‖realToArray ((identityPower (n i) (d i) (t i) ∘ streamEntries (n i) (d i) (t i))) - realToArray (G i) - Z i‖ ≤ δ i)
    (hl : ∀ᶠ i in atTop, ‖Z i - realToArray (fun j => ∑ k ∈ s i (streamEntries (n i) (d i) (t i) j),
      (c i (streamEntries (n i) (d i) (t i) j) k : ℝ) * (2 : ℝ) ^ k)‖ ≤ η i)
    (he : ∀ᶠ i in atTop, δ i + η i +
      sqrt ((∑ j, (∑ k ∈ s i (streamEntries (n i) (d i) (t i) j), |(c i (streamEntries (n i) (d i) (t i) j) k : ℝ)|) ^ 2) /
        ((2 : ℝ) ^ (b i + 1)) ^ 2) ≤ (2 : ℝ) ^ (-(U i ^ 350)))
    (hb : ∀ᶠ i in atTop, 0 < b i)
    (ha : 0 < a) (hD : ∀ᶠ i in atTop, 1 < D i)
    (hscale : Tendsto (fun i => log (U i) / log (D i)) atTop (𝓝 0)) :
    let q := fun i => ⌈(b i : ℝ) * D i ^ (a / 2)⌉₊
    let R := fun i j => dyadicTrunc (s i j) (c i j) (b i)
    ∀ᶠ i in atTop, ∀ 
      (hG : ∀ z, ∃ k : ℤ, G i z = 2 ^ q i * (k : ℝ))
      {J : Type} [Fintype J] [Nonempty J] (L : ℕ)
    (C H : J → Type)
    [∀ v, Fintype (C v)] [∀ v, Fintype (H v)]
    [∀ v, DecidableEq (C v)] [∀ v, DecidableEq (H v)]
    (poly : J → Polynomial GaussianInt)
    (left : ∀ v, Matrix (EndIndex (n i) (d i)) (C v × H v) (Polynomial GaussianInt))
    (right : ∀ v, Matrix (C v × H v) (EndIndex (n i) (d i)) (Polynomial GaussianInt))
    (l m r : J → ℕ)
    (hl : ∀ v, entryDegreeLE (left v) (l v)) (hr : ∀ v, entryDegreeLE (right v) (r v))
    (budget : ∀ v, (poly v).natDegree + (t i) * (l v + (n i)*m v + r v) ≤ 2*L)
    (w : ℝ) (width h : J → ℝ) (hb : 0 ≤ w - (t i)*((sqrt (1 + 4 * (((U i)^20)⁻¹)^2) - 1) / 2)/2)
    (ρ : J → ℕ)
    (V : ∀ v, Fin (n i) → Bool → Matrix (H v) (H v) GaussianInt[X])
    (P : ∀ v, Fin (n i) → Bool → Matrix (C v × H v) (Fin (ρ v)) GaussianInt[X])
    (stepD : ∀ v, Fin (n i) → Bool → Matrix (Fin (ρ v)) (C v × H v) GaussianInt[X])
    (aV aP aD : J → ℕ)
    (hV : ∀ v j bit, entryDegreeLE (V v j bit) (aV v))
    (hP : ∀ v j bit, entryDegreeLE (P v j bit) (aP v))
    (hdStep : ∀ v j bit, entryDegreeLE (stepD v j bit) (aD v))
    (hmStep : ∀ v, max (aV v) (aP v + aD v) ≤ m v)
    (hρ : ∀ v, (ρ v : ℝ) ≤ (Fintype.card (C v) : ℝ) * Fintype.card (H v) * ((U i)^500)⁻¹)
    (hwidth : ∀ v, width v ≤ (U i))
    (hs : 0 < (n i)) (hu : 40 ≤ (U i)) (hsu : ((n i):ℝ) ≤ (U i))
    (hc : ∀ v, log (Fintype.card (C v)) / log 2 ≤ width v)
    (hh : ∀ v, log (Fintype.card (H v)) / log 2 ≤ h v)
    (data : J → ℝ)
    (hdim : ∀ v, width v + h v ≤ ((n i) : ℝ) + data v + ((U i)^100)⁻¹)
    (hgap : ∀ v, 1 ≤ ((n i) : ℝ) - 2 * h v)
    (hideal : ∀ v, ((t i) : ℝ) * ((∑ j ∈ Finset.range (n i),
      idealStation ((U i)^20)⁻¹ (stationAbscissa (n i) (U i) (j+1))) + data v) ≤ w)
    (kL mJ : ℕ) 
    (hL : L ≤ 2^kL) (hJ : Fintype.card J ≤ 2^mJ)
    (hn : (kL:ℝ) ≤ A*(U i)) (hmJ : (mJ:ℝ) ≤ B*(U i)),
    let M := fun (v : J) (bits : Fin (n i) → Fin 2) (k : ℕ) =>
      if hi : k < (n i) then
        let j := (⟨k,hi⟩ : Fin (n i)).rev
        let bit := decide (bits ⟨k,hi⟩ = 1)
        polynomialStep (V v j bit) (P v j bit) (stepD v j bit)
      else 0
    let p : J → ChainEntries (n i) (d i) (t i) → Polynomial GaussianInt := fun v => weightedChain (poly v) (M v) (left v) (right v)
    (∀ j, s i j = gaussianSupport L (∑ v, p v j)) →
    (∀ j, c i j = gaussianRealCoeff L (∑ v, p v j)) →
    w = (∑ j : SharedEdge (n i) (t i), (log (Fintype.card (edgeAlphabet (d i) j)) /
        log 2) * Q484.Tensor.δ (chainPosition (n i) (U i) '' edgeSupport j)) →
    log (d i) / log 2 ≤ U i → False := by
  intro q R
  filter_upwards [hd, htimes, networkExclusion1939 extension comparison boundary 10 A B
    n d t hd G Z s c U D δ η b a htimes hu ht hl he hb ha hD hscale] with i hdi hti app
  intro hG J _ _ L C H _ _ _ _ poly left right l m r hleft hright budget w width h
    hbase ρ V P stepD aV aP aD hV hP hdStep hmStep hρ hwidth hs hu' hsu hc hh data
    hdim hgap hideal kL mJ hL hJ hn hmJ M p hsupport hcoeff hw hlog
  obtain ⟨hp, inc, y, hy, tree⟩ := actualStationWitness29 hs hu' hsu
  have hγ := (stationSaving1935 (U i) (t i) (by linarith) hti).1.2
  have hdiam := chainDiameter1943 hdi hsu hlog hti hγ (chainPosition (n i) (U i)) inc y hy tree
  exact app hp inc y hy hG tree L C H poly left right l m r hleft hright budget
    w width h hbase ρ V P stepD aV aP aD hV hP hdStep hmStep hρ hwidth hs hu' hsu
    hc hh data hdim hgap hideal kL mJ hL hJ hn hmJ hsupport hcoeff hw hdiam

#print axioms actualNetworkExclusion1945
end Q484.Spectral
