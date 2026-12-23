import JMapBridgeN6AtlasPairFromGlobal
import JMapBridgeN6AtlasNormalizedLift
import JMapBridgeN6AtlasNormalizedSupport
import JMapBridgeN6AtlasGlobalDerivativeSupport
import JMapBridgeN6AtlasAdjoint

namespace Q484.PackSeven
open Q484.Projection MeasureTheory Topology
open scoped ContDiff ComplexConjugate InnerProductSpace
set_option maxHeartbeats 4000000

/- N6Kodaira 在 n6CreationJet 的 adj 调用处回接。实际核心 E 和图册 X、V、α、
   U、Ω、e、p 须给出覆盖、双向逆与连续可测性。μ、μ₀、push 和 pairing
   由同一整体内积与体积给出。S、F、r、inj、zero、frame、nz、hr、outside
   待由原截面读数、标架和零延拓验证。ρ 须为有支撑控制的正覆盖，multiply
   须由归一化乘法封闭性给出。D、A、w、a、M、光滑性和两个局部算子公式
   须代入真实几何数据。湮灭和交换关系另行回接，原件到位后共同复验。 -/
theorem n6AtlasGlobalAdjoint {I E X α : Type*} [Fintype α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace X] [MeasurableSpace X]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V]
    (D A : I → E →ₗ[ℝ] E) (μ : Measure X) (μ₀ : Measure V) [μ₀.IsAddHaarMeasure]
    (F : α → E →ₗ[ℝ] (V → ℂ)) (Ω : α → Set V) (U : α → Set X)
    (e : α → X → V) (p : α → V → X) (S : E → X → ℂ) (r : α → X → ℂ)
    (cover : ∀ x, ∃ k, x ∈ U k)
    (maps : ∀ k x, x ∈ U k → e k x ∈ Ω k)
    (back : ∀ k y, y ∈ Ω k → p k y ∈ U k)
    (rightInv : ∀ k y, y ∈ Ω k → e k (p k y) = y)
    (leftInv : ∀ k x, x ∈ U k → p k (e k x) = x)
    (hΩ : ∀ k, IsOpen (Ω k)) (hU : ∀ k, MeasurableSet (U k))
    (ce : ∀ k, ContinuousOn (e k) (U k)) (cp : ∀ k, ContinuousOn (p k) (Ω k))
    (he : ∀ k, Measurable (e k)) (push : ∀ k, (μ.restrict (U k)).map (e k) = μ₀.restrict (Ω k))
    (inj : Function.Injective S) (zero : S 0 = 0)
    (frame : ∀ k u x, x ∈ U k → S u x = r k x * F k u (e k x))
    (nz : ∀ k x, x ∈ U k → r k x ≠ 0)
    (outside : ∀ k v, (∀ x ∉ U k, S v x = 0) → ∀ y ∉ Ω k, F k v y = 0)
    (ρ : α → X → ℝ) (hn : ∀ k x, 0 ≤ ρ k x) (hp : ∀ x, ∃ k, 0 < ρ k x)
    (compact : ∀ k, HasCompactSupport (ρ k)) (inside : ∀ k, tsupport (ρ k) ⊆ U k)
    (multiply : ∀ k u, ∃ v, ∀ x, S v x = ((ρ k x / ∑ l, ρ l x : ℝ) : ℂ) * S u x)
    (M : ℕ) (a : α → V → ℝ) (w : α → I → V)
    (pairing : ∀ u v, ⟪u,v⟫_ℝ = (∫ x, S u x * conj (S v x) ∂μ).re)
    (hr : ∀ k x, x ∈ U k → ‖r k x‖ = a k (e k x) ^ M)
    (ha : ∀ k x, 0 < a k x) (hs : ∀ k, ContDiff ℝ 2 (a k))
    (smooth : ∀ k u, ContDiff ℝ 1 (F k u))
    (coordD : ∀ k i u x, x ∈ Ω k → F k (D i u) x = n6Dbar (F k u) x (w k i))
    (coordA : ∀ k i v x, x ∈ Ω k → F k (A i v) x =
      n6BKAdj (n6FramePotential (fun y => a k y ^ M)) (w k i) (F k v) x) :
    ∀ i u v, ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ := by
  let χ := fun k x => ρ k x / ∑ l, ρ l x
  obtain ⟨sep,L,globalAct,act,part⟩ := n6AtlasNormalizedLift F Ω U e p S r
    cover maps back rightInv leftInv inj zero frame nz ρ hn hp multiply
  have supp (k : α) (u : E) : tsupport (S (L k u)) ⊆ U k := by
    refine Set.Subset.trans ?_ (inside k)
    change closure (Function.support (S (L k u))) ⊆ closure (Function.support (ρ k))
    apply closure_mono
    intro x hx
    change S (L k u) x ≠ 0 at hx
    change ρ k x ≠ 0
    intro eq
    apply hx
    rw [globalAct]
    change ((ρ k x / ∑ l, ρ l x : ℝ) : ℂ) * S u x = 0
    rw [eq, zero_div, Complex.ofReal_zero, zero_mul]
  have vanish (k : α) (u : E) (x : X) (hx : x ∉ U k) : S (L k u) x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (supp k u h))
  obtain ⟨cpct,spt⟩ := n6AtlasNormalizedSupport ρ hn hp U Ω compact inside e p ce
    (fun k _ h => maps k _ h) (fun k _ h => back k _ h) rightInv F L
    (fun k => act k k) (fun k u => outside k (L k u) (vanish k u))
  have der := n6AtlasGlobalDerivativeSupport D F Ω U e S r cover maps frame nz p
    hΩ cp back rightInv leftInv w coordD
  have pairAt (k : α) := n6AtlasPairFromGlobal μ μ₀ (U k) (Ω k) (hU k) (e k)
    (he k) (push k) S (F k) (r k) (a k) M pairing (frame k) (hr k)
    (hs k).continuous (fun u => (smooth k u).continuous)
  refine n6AtlasAdjoint D A μ₀ F Ω (fun k => (hΩ k).measurableSet) sep L
    (fun k l y => χ l (p k y)) act part M a w ha hs smooth cpct spt coordD coordA
    (fun k u => pairAt k (L k u) (vanish k u)) ?_
  intro k i u v
  refine pairAt k (D i (L k u)) ?_ v
  intro x hx
  exact image_eq_zero_of_notMem_tsupport (fun h => hx (supp k u (der i (L k u) h)))

#print axioms n6AtlasGlobalAdjoint
end Q484.PackSeven
