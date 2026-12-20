import Q484.Signed.CMVeloLogScale
import Q484.Eight3.ActualIso

namespace Q484.Signed
open Q484.Height Q484.Rank Filter Topology PowerSeries WeierstrassCurve.Affine Module
open scoped TensorProduct

theorem cm_chart_torsion_kernel {G M K : Type*} [AddCommGroup G] [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [CompactSpace M]
    [T2Space M] [TotallyDisconnectedSpace M] [Field K]
    (loc : G →+ M) (u : G →+ K)
    (near : ∀ᶠ A in comap loc (𝓝 0), A ≠ 0 → u A ≠ 0) :
    ∀ y, u y = 0 → ∃ m : ℕ, 0 < m ∧ m • y = 0 := by
  obtain ⟨U,hu,good⟩ := bernardi_neighborhood loc near
  let _ : (U.comap loc).FiniteIndex := bernardi_comap_finiteIndex loc U hu
  obtain ⟨n,hn,mem⟩ := common_local_multiple (A := fun _ : Unit => G) (fun _ => U.comap loc)
  intro y hy
  refine ⟨n, hn, ?_⟩
  by_contra h
  have hnz : n • y ≠ 0 → u (n • y) ≠ 0 := by
    apply good
    exact mem () y
  exact hnz h (by rw [map_nsmul, hy, smul_zero])
variable {K : Type*} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] {E E' : WeierstrassCurve K} {v w : PowerSeries K}

variable {G G' M M' : Type*} [AddCommGroup G] [AddCommGroup G'] [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [CompactSpace M]
    [T2Space M] [TotallyDisconnectedSpace M] [AddCommGroup M']
    [TopologicalSpace M'] [IsTopologicalAddGroup M'] [CompactSpace M']
    [T2Space M'] [TotallyDisconnectedSpace M']

set_option maxHeartbeats 900000 in
theorem cm_actual_iso_chart_subspace (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (d : SigmaFormalChart E v) (d' : SigmaFormalChart E' w)
    (loc : G →+ M) (loc' : G' →+ M') (u : G →+ K) (u' : G' →+ K)
    (i : G →+ E.toAffine.Point) (j : G' →+ E'.toAffine.Point)
    (f : E.toAffine.Point →+ E'.toAffine.Point) (f₀ : G →+ G')
    (comm : ∀ P, f (i P) = j (f₀ P)) (l : ℚ) (hl : l ≠ 0)
    (hu : Tendsto u (comap loc (𝓝 0)) (𝓝 0))
    (hu' : Tendsto u' (comap loc' (𝓝 0)) (𝓝 0))
    (chart : ∀ᶠ P in comap loc (𝓝 0), P ≠ 0 → u P ≠ 0 ∧ d.atPoint (u P) (i P))
    (chart' : ∀ᶠ Q in comap loc' (𝓝 0), Q ≠ 0 → u' Q ≠ 0 ∧ d'.atPoint (u' Q) (j Q))
    (scale : ∀ᶠ z in 𝓝 (0 : K), z ≠ 0 → ∀ A, d.atPoint z A → d'.atPoint ((l : K)*z) (f A))
    (g : E.toAffine.Point →+ E'.toAffine.Point) (g₀ : G →+ G')
    (comm' : ∀ P, g (i P) = j (g₀ P)) (r : ℚ) (hr : r ≠ 0)
    (scale' : ∀ᶠ z in 𝓝 (0 : K), z ≠ 0 → ∀ A, d.atPoint z A →
      d'.atPoint ((r : K)*z) (g A))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → G) (b : Basis ι ℚ (ℚ ⊗[ℤ] G))
    (hb : ∀ i, b i = rationalTensor G (P i))
    (U : Submodule ℚ (ℚ ⊗[ℤ] G)) :
    U.map (f₀.toIntLinearMap.baseChange ℚ) = U.map (g₀.toIntLinearMap.baseChange ℚ) := by
  refine cm_actual_iso_subspace u u' f₀ g₀ (cm_chart_torsion_kernel loc' u' ?_)
    l r hl hr ?_ ?_ P b hb U
  · filter_upwards [chart'] with Q h using fun hQ => (h hQ).1
  · exact cm_velo_log_scale p d d' loc loc' u u' i j f f₀ comm (l : K) hu hu' chart chart' scale
  · exact cm_velo_log_scale p d d' loc loc' u u' i j g g₀ comm' (r : K) hu hu' chart chart' scale'

end Q484.Signed

