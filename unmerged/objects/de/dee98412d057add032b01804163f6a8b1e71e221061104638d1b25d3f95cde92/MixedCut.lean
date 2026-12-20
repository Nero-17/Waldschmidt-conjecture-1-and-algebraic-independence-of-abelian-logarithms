import Q484.ChartPhysical.MixedBalls
import Q484.FourierCut.GridThickening
import Q484.Readout.GridComplete
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
namespace Q484.ChartPhysical
open Q484.FourierCut Q484.ReceivingFull Q484.Mixed
open Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase Q484.Scales
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
variable {Idx : Type} [Fintype Idx]

theorem mixed_grid_thickening
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp)
    {n dim l : ℕ} {σ T : Type} [Fintype σ] [Fintype T] [DecidableEq T]
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (f : A.variety.left ⟶ space Idx K) (i : Idx) (hi : f ⁻¹ᵁ U K i ≠ ⊥)
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U)
    {m D : ℕ → ℕ} (h : PaperScale m D) {power : ℕ} (hp : 2 ≤ power) :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ j in atTop,
      let R := smoothR (m j)
      let N := m j ^ power
      let eta := 8 * (R ^ b)⁻¹
      let rho := (R ^ ((b : ℝ) + 1))⁻¹
      0 < N ∧ 0 < eta ∧ rho ≤ eta ∧ ∀ [NeZero N],
      ∃ (bad : Finset (FullGrid (Fin n ⊕ T) N)) (S : Set (Fin l → ℝ)),
        bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n ⊕ T) N) ∧
        (∀ x ∉ bad, 3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (fullGridEquiv _ N x ∘ ιe)) Sᶜ) ∧
        (∀ y ∈ S, ∀ a, eta ≤ y a ∧ y a ≤ 1 - eta) ∧
        generatorBalls (mixedGridGenerators (E := E) e ιe exp basis C) S eta rho ((2 : ℝ)^⌈R^2⌉₊) := by
  classical
  obtain ⟨B,r,hB,hballs⟩ := mixed_grid_balls hexp e ιe basis f i C hC
  have hd : 0 < l := lt_of_le_of_lt (Nat.zero_le _) (ιe.symm (.inl ())).isLt
  let lift : Option (Fin dim) → (Fin l → ℂ) →L[ℂ] (Fin n → ℂ) :=
    fun a => ContinuousLinearMap.pi fun j =>
      ContinuousLinearMap.proj (mixedBlock e (mixedDirectionIndex e ιe) a j)
  have hsur (a) : Function.Surjective (lift a) := by
    intro v
    let g := mixedBlock e (mixedDirectionIndex e ιe) a
    refine ⟨Function.extend g v 0, ?_⟩
    funext j
    change Function.extend g v 0 (g j) = v j
    exact g.injective.extend_apply v 0 j
  let F := fun (a : Option (Fin dim)) (_ : Fin 1) (y : Fin l → ℝ) =>
    projectiveNorm (projectPoint E f (exp (basis (lift a (complexify y))))) i
  obtain ⟨c,U₀,hc,_,hh⟩ := option_site_geometry F hd (fun a _ =>
    lift_projective_count hexp hs basis.symm hd (lift a) (hsur a) f i hi)
  filter_upwards [grid_margin h l ((dim+1)*1) power (by omega) c U₀ hc] with b hb
  filter_upwards [hb,pole_scale_bound h (show 1 ≤ B by linarith) (Nat.cast_nonneg (α := ℝ) b) r]
    with j hj hscale
  intro R N eta rho
  obtain ⟨W,Z,hn,hw,ht,he₀,hm₀,he,hle,_,hz,hcap,hscale₀⟩ := hj
  dsimp only at hscale
  rw [Real.rpow_natCast] at hscale
  have hr : 0 < R := smoothR_pos _
  have hm : (R ^ b)⁻¹ ≤ eta := le_mul_of_one_le_left (by positivity) (by norm_num)
  refine ⟨hn,he,hscale.1.trans hm,?_⟩
  intro inst
  obtain ⟨bad,S,hcard,hsep,hbox,hf⟩ := hh N W eta hn hw ht he₀ hm₀ Z _ eta he hz hcap hscale₀
  let q : FullGrid (Fin n ⊕ T) N ≃ (Fin l → Fin N) :=
    (fullGridEquiv _ N).trans (Equiv.arrowCongr ιe.symm (Equiv.refl _))
  refine ⟨bad.map q.symm.toEmbedding,S,?_,?_,hbox,?_⟩
  · rw [Finset.card_map, Fintype.card_congr q]
    exact hcard
  · intro x hx
    apply hsep (q x)
    intro hx'
    exact hx (Finset.mem_map.mpr ⟨q x,hx',q.symm_apply_apply x⟩)

  have hρ : rho ≤ eta / (2 * B) :=
    hscale.2.1.trans (div_le_div_of_nonneg_right hm (by linarith))
  have hw : B * (eta ^ r)⁻¹ ≤ (2 : ℝ)^⌈R^2⌉₊ := by
    refine le_trans ?_ hscale.2.2
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact (inv_le_inv₀ (pow_pos he _) (by positivity)).mpr (pow_le_pow_left₀ (by positivity) hm _)
  intro x hx
  obtain ⟨ha,hu⟩ := hballs eta S he hle hbox (fun y hy a => hf y hy a 0) x hx
  exact ⟨fun l => (ha l).mono (Metric.closedBall_subset_closedBall hρ),
    fun y hy l => (hu y (Metric.closedBall_subset_closedBall hρ hy) l).trans hw⟩

end Q484.ChartPhysical

