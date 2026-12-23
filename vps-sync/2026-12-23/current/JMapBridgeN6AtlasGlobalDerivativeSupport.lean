import JMapBridgeN6AtlasLocalDerivativeSupport

namespace Q484.PackSeven
open Q484.Projection Topology

/- N6Kodaira 在 n6AtlasAdjoint 的 pairD 域外零步骤对 L k u 调用本引理，
再以原截断支撑包含域内，推出导数在域外为零。须由实际双向图消去
cover、maps、hΩ、cont、into、right、left，以同一截面读数和标架
落实 frame、nz、coordD。测度换元与局部配对仍由原几何提供。 -/
theorem n6AtlasGlobalDerivativeSupport {I E X α : Type*} [TopologicalSpace X]
    [AddCommGroup E] [Module ℝ E]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (D : I → E →ₗ[ℝ] E) (F : α → E →ₗ[ℝ] (V → ℂ)) (Ω : α → Set V)
    (U : α → Set X) (e : α → X → V) (S : E → X → ℂ) (r : α → X → ℂ)
    (cover : ∀ x, ∃ k, x ∈ U k)
    (maps : ∀ k x, x ∈ U k → e k x ∈ Ω k)
    (frame : ∀ k u x, x ∈ U k → S u x = r k x * F k u (e k x))
    (nz : ∀ k x, x ∈ U k → r k x ≠ 0)
    (p : α → V → X) (hΩ : ∀ k, IsOpen (Ω k))
    (cont : ∀ k, ContinuousOn (p k) (Ω k))
    (into : ∀ k y, y ∈ Ω k → p k y ∈ U k)
    (right : ∀ k y, y ∈ Ω k → e k (p k y) = y)
    (left : ∀ k x, x ∈ U k → p k (e k x) = x)
    (w : α → I → V)
    (coordD : ∀ k i u y, y ∈ Ω k → F k (D i u) y = n6Dbar (F k u) y (w k i)) :
    ∀ i u, tsupport (S (D i u)) ⊆ tsupport (S u) := by
  intro i u
  refine closure_minimal ?_ isClosed_closure
  intro x hx
  change S (D i u) x ≠ 0 at hx
  obtain ⟨k,hk⟩ := cover x
  have he := maps k x hk
  have hn : n6Dbar (F k u) (e k x) (w k i) ≠ 0 := by
    intro hz
    exact hx (by rw [frame k _ x hk, coordD k i u _ he, hz, mul_zero])
  have mem : e k x ∈ tsupport (F k u) :=
    n6DbarTSupportSubset (F k u) (w k i) (subset_closure (show e k x ∈ Function.support (fun y => n6Dbar (F k u) y (w k i)) from hn))
  by_contra off
  have hop : IsOpen (tsupport (S u))ᶜ := isClosed_closure.isOpen_compl
  have atp : ContinuousAt (p k) (e k x) :=
    (cont k _ he).continuousAt ((hΩ k).mem_nhds he)
  have out : p k (e k x) ∈ (tsupport (S u))ᶜ := by
    rw [left k x hk]
    exact off
  have near : Ω k ∩ (p k) ⁻¹' (tsupport (S u))ᶜ ∈ 𝓝 (e k x) :=
    Filter.inter_mem ((hΩ k).mem_nhds he) (atp (hop.mem_nhds out))
  obtain ⟨O,hO,op,hxO⟩ := mem_nhds_iff.mp near
  have sub : Function.support (F k u) ⊆ Oᶜ := by
    intro y hy hyO
    obtain ⟨hyΩ,hyout⟩ := hO hyO
    have hyU := into k y hyΩ
    have hne : S u (p k y) ≠ 0 := by
      rw [frame k u _ hyU, right k y hyΩ]
      exact mul_ne_zero (nz k _ hyU) hy
    exact hyout (subset_closure (show p k y ∈ Function.support (S u) from hne))
  exact (closure_minimal sub op.isClosed_compl mem) hxO

#print axioms n6AtlasGlobalDerivativeSupport
end Q484.PackSeven
