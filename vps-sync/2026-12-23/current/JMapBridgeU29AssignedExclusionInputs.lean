import U29_fix1949
import U29AssignedPolynomialRelabel
namespace Q484.Spectral
open Polynomial
open Q484.Unnumbered20 Q484.Criterion Real Q484.Tensor Q484.OneEquation Q484.Perimeter Filter Topology
open scoped Classical
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192


private theorem u29AssignedVDegree {s A : ℕ} {H : Type}
    (c : Fin s → Fin 2 → Fin A → Matrix H H GaussianInt[X]) (d : ℕ)
    (hc : ∀ j b u, entryDegreeLE (c j b u) d) (j : Fin s) (b : Bool) :
    entryDegreeLE (u29V c j b) d := by
  intro x y
  rw [u29V, Matrix.of_apply]
  split
  · exact hc j.rev (if b then 1 else 0) x.1 x.2 y.2
  · simp

/-- U29_actual integration. Call u29AssignedExclusionInputs where
networkExclusion1939 receives the actual weighted network after U29_weight
and U29_count. Replace the parameters c', P', Q', left, right, poly,
hsupport and hcoeff by the same assigned family and its summed Laurent
data at shift L. Discharge the original degree, rank, kL and mJ budgets
from the count proof, and hbase, hdim, hideal, hw and hdiam from the
station estimates. Supply hgap separately for every relabelled block.
Keep the original ATG, tree, G, Z and ht, hl, he inputs at that call.
Eliminate these bridge assumptions with their checked sources and recheck. -/
theorem u29AssignedExclusionInputs (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (cap A B : ℝ)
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
    ∀ᶠ i in atTop, ∀ {T : Type} [Fintype T] [Nontrivial (ChainSites (n i))]
      (hp : Function.Injective (chainPosition (n i) (U i)))
      (inc : ChainSites (n i) ↪ T) (y : T → ℝ × ℝ)
      (hy : ∀ j, y (inc j) = chainPosition (n i) (U i) j)
      (hG : ∀ z, ∃ k : ℤ, G i z = 2 ^ q i * (k : ℝ))
      (tree : TreeSpan y Set.univ (1+2*((sqrt (1 + 4*((U i^20)⁻¹)^2) - 1)/2)))
      {J : Type} [Fintype J] [Nonempty J] (L : ℕ)

    (I H : J → Type) (copies : J → ℕ)
    [∀ v, Fintype (I v)] [∀ v, Fintype (H v)]
    [∀ v, DecidableEq (I v)] [∀ v, DecidableEq (H v)]
    (poly : J → Polynomial GaussianInt)
    (left : ∀ v, Matrix (EndIndex (n i) (d i)) (Fin (copies v) × (I v × H v)) GaussianInt[X])
    (right : ∀ v, Matrix (Fin (copies v) × (I v × H v)) (EndIndex (n i) (d i)) GaussianInt[X])
    (l m r : J → ℕ)
    (hleft : ∀ v, entryDegreeLE (left v) (l v)) (hright : ∀ v, entryDegreeLE (right v) (r v))
    (budget : ∀ v, (poly v).natDegree + (t i) * (l v + (n i)*m v + r v) ≤ 2*L)
    (w : ℝ) (width h : J → ℝ) (hbase : 0 ≤ w - (t i)*((sqrt (1 + 4 * (((U i)^20)⁻¹)^2) - 1) / 2)/2)
    (ρ : J → ℕ)

    (c' : ∀ v, Fin (n i) → Fin 2 → Fin (copies v) → Matrix (H v) (H v) GaussianInt[X])
    (P' : ∀ v, Fin (n i) → Fin 2 →
      Matrix (Fin (copies v) × (I v × H v)) (Fin (ρ v)) GaussianInt[X])
    (Q' : ∀ v, Fin (n i) → Fin 2 →
      Matrix (Fin (ρ v)) (Fin (copies v) × (I v × H v)) GaussianInt[X])
    (aV aP aD : J → ℕ)
    (hV : ∀ v j bit u, entryDegreeLE (c' v j bit u) (aV v))
    (hP : ∀ v j bit, entryDegreeLE (P' v j bit) (aP v))
    (hdStep : ∀ v j bit, entryDegreeLE (Q' v j bit) (aD v))
    (hmStep : ∀ v, max (aV v) (aP v + aD v) ≤ m v)
    (hρ : ∀ v, (ρ v : ℝ) ≤ (Fintype.card (I v) : ℝ) * Fintype.card (Fin (copies v) × H v) * ((U i)^500)⁻¹)
    (hwidth : ∀ v, width v ≤ (U i))
    (hs : 0 < (n i)) (huLarge : 40 ≤ (U i)) (hsu : ((n i):ℝ) ≤ (U i))
    (hc : ∀ v, log (Fintype.card (I v)) / log 2 ≤ width v)
    (hh : ∀ v, log (Fintype.card (Fin (copies v) × H v)) / log 2 ≤ h v)
    (data : J → ℝ)
    (hdim : ∀ v, width v + h v ≤ ((n i) : ℝ) + data v + ((U i)^100)⁻¹)
    (hgap : ∀ v, 1 ≤ ((n i) : ℝ) - 2 * h v)
    (hideal : ∀ v, ((t i) : ℝ) * ((∑ j ∈ Finset.range (n i),
      idealStation ((U i)^20)⁻¹ (stationAbscissa (n i) (U i) (j+1))) + data v) ≤ w)
    (kL mJ : ℕ) 
    (hL : L ≤ 2^kL) (hJ : Fintype.card J ≤ 2^mJ)
    (hn : (kL:ℝ) ≤ A*(U i)) (hmJ : (mJ:ℝ) ≤ B*(U i)),

    let p : J → ChainEntries (n i) (d i) (t i) → Polynomial GaussianInt :=
      fun v => assignedChain (c' v) (P' v) (Q' v) (poly v) (left v) (right v)
    (∀ j, s i j = gaussianSupport L (∑ v, p v j)) →
    (∀ j, c i j = gaussianRealCoeff L (∑ v, p v j)) →
    w = (∑ j : SharedEdge (n i) (t i), (log (Fintype.card (edgeAlphabet (d i) j)) /
        log 2) * Q484.Tensor.δ (chainPosition (n i) (U i) '' edgeSupport j)) →
    siteDiameter (chainPosition (n i) (U i)) *
      (log (Fintype.card (∀ j, siteBasis (n i) (d i) (t i) j)) / log 2)
        ≤ cap * U i ^ 101 → False := by

  intro q R
  filter_upwards [networkExclusion1939 extension comparison boundary cap A B n d t
    hd G Z s c U D δ η b a htimes hu ht hl he hb ha hD hscale] with i excl
  intro T _ _ hp inc y hy hG tree J _ _ L I H copies _ _ _ _ poly left right l m r
    hleft hright budget w width h hbase ρ c' P' Q' aV aP aD hV hP hdStep hmStep hρ
    hwidth hs huLarge hsu hc hh data hdim hgap hideal kL mJ hL hJ hn hmJ p
    hsupport hcoeff hw hdiam
  let swap := fun v => u29Swap (I v) (H v) (copies v)
  let left' := fun v => (left v).submatrix id (swap v)
  let right' := fun v => (right v).submatrix (swap v) id
  have dl (v : J) : entryDegreeLE (left' v) (l v) :=
    fun x z => hleft v x (swap v z)
  have dr (v : J) : entryDegreeLE (right' v) (r v) :=
    fun x z => hright v (swap v x) z
  have dp (v : J) (j : Fin (n i)) (bit : Bool) :
      entryDegreeLE (u29P (P' v) j bit) (aP v) :=
    fun x z => hP v j.rev (if bit then 1 else 0) (swap v x) z
  have dq (v : J) (j : Fin (n i)) (bit : Bool) :
      entryDegreeLE (u29Q (Q' v) j bit) (aD v) :=
    fun x z => hdStep v j.rev (if bit then 1 else 0) x (swap v z)
  refine excl hp inc y hy hG tree L I (fun v => Fin (copies v) × H v)
    poly left' right' l m r dl dr budget w width h hbase ρ
    (fun v => u29V (c' v)) (fun v => u29P (P' v)) (fun v => u29Q (Q' v))
    aV aP aD (fun v => u29AssignedVDegree (c' v) (aV v) (hV v)) dp dq hmStep
    hρ hwidth hs huLarge hsu hc hh data hdim hgap hideal kL mJ hL hJ hn hmJ
    ?_ ?_ hw hdiam
  · intro z
    exact (hsupport z).trans
      (u29AssignedSum c' P' Q' poly left right z L).2.1
  · intro z
    exact (hcoeff z).trans
      (u29AssignedSum c' P' Q' poly left right z L).2.2

#print axioms u29AssignedExclusionInputs
end Q484.Spectral
