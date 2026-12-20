import Q484.MixedSlots.ThreeGridProductPoleN6
import Q484.MixedSlots.ThreeGridRadiusN6
import Q484.FourierCut.CompactPieces
namespace Q484.ChartPhysical
open Q484.FourierCut Q484.Scales Q484.Arch Metric Filter
open scoped PeriodPair Topology
set_option maxHeartbeats 2400000
theorem threeGridCoverN6 {ι : Type} [Fintype ι] {d : ℕ} (pp : ι → PeriodPair)
    (z w : ι → (Fin d → ℂ) →ₗ[ℂ] ℂ) :
    ∃ (p : ℕ) (K : Fin p → Set (Fin d → ℂ)) (h : Fin p → (Fin d → ℂ) → ℂ),
      (∀ i, IsCompact (K i)) ∧ (complexCube d ⊆ ⋃ i, K i) ∧
      (∀ i, ∃ (x : Fin d → ℂ) (b : ι → (Fin d → ℂ) → ℂ), h i = (fun y => ∏ j, b j y) ∧
        ∀ j, b j = (fun _ => 1) ∨ b j = (fun y => z j y - z j x)) ∧
      ∀ {m D : ℕ → ℕ}, PaperScale m D → ∀ {u : ℝ}, 0 ≤ u →
      ∀ᶠ n in atTop, let x := smoothR (m n)
      let η := (x ^ u)⁻¹
      ∀ ε : ℝ, 0 < ε →
        generatorBalls (threeGridManyVectorN6 pp z w) (siteDomain ε (localPole K h η))
          η (x ^ (u+1))⁻¹ ((2:ℝ)^⌈x^2⌉₊) := by
  classical
  choose h g hh hg he hs using threeGridProductPoleN6 pp z w
  let U := fun x => {y | AnalyticAt ℂ (h x) y ∧
    (∀ j, AnalyticAt ℂ (fun v => g x v j) y) ∧
    (h x y ≠ 0 → ∀ j, g x y j = threeGridManyVectorN6 pp z w y j * h x y ^ 3)}
  have hu (x : Fin d → ℂ) : x ∈ interior (U x) := by
    apply mem_interior_iff_mem_nhds.mpr
    exact (hh x).eventually_analyticAt.and
      ((eventually_all.mpr fun j => (hg x j).eventually_analyticAt).and (he x))
  obtain ⟨p,t,K,δ,hk,cover,hδ,sub,_⟩ := compactPiecesOfOpenCover
    (fun x => interior (U x)) (fun _ => isOpen_interior) (fun x _ => ⟨x,hu x⟩)
  have atU (i : Fin p) (y) (hy : y ∈ cthickening (δ i) (K i)) : y ∈ U (t i) :=
    interior_subset (sub i hy)
  refine ⟨p,K,fun i => h (t i),hk,cover,fun i => ⟨t i,hs (t i)⟩,?_⟩
  intro m D scale u hpos
  exact threeGridRadiusN6 pp z w K hk cover δ hδ (fun i => h (t i))
    (fun i y hy => (atU i y hy).1) (fun i => g (t i))
    (fun i j y hy => (atU i y hy).2.1 j) (fun i y hy => (atU i y hy).2.2) scale hpos
#print axioms threeGridCoverN6
end Q484.ChartPhysical
