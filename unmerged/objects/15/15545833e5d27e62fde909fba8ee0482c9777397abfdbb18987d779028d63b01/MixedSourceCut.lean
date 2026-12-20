import Q484.ChartPhysical.MixedSourceBalls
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

theorem mixed_source_thickening
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp)
    {n dim l : ℕ} {σ T : Type} [Fintype σ] [Fintype T] [DecidableEq T]
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (U₀ : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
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
        generatorBalls (mixedSourceGenerators (E := E) e ιe exp basis U₀ C) S eta rho ((2 : ℝ)^⌈R^2⌉₊) := by
  classical
  obtain ⟨B,r,hB,hballs⟩ := mixed_source_balls hexp e ιe basis U₀ f i C hC
  have hd : 0 < l := lt_of_le_of_lt (Nat.zero_le _) (ιe.symm (.inl ())).isLt
  let lift := mixedSourceLift e ιe basis U₀
  have hsur (a) : Function.Surjective (lift a) := by
    intro v
    let read : Letter (Fin n ⊕ T) → ℂ
      | .inl _ => 0
      | .inr (.inl (.inl i)) => v i
      | .inr (.inr (.inl i, _)) => v i
      | _ => 0
    let y := read ∘ ιe
    refine ⟨y, basis.injective ?_⟩
    change basis (mixedSourceLift e ιe basis U₀ a y) = basis v
    rw [mixedSourceLift_apply]
    have hb : y ∘ mixedBlock e (mixedDirectionIndex e ιe) a = v := by
      funext i
      cases a with
      | none => simp [y, mixedDirectionBlock_none, read]
      | some j => simp [y, mixedDirectionBlock_some, read]
    have hy : y ((mixedDirectionIndex e ιe).symm (.inl ())) = 0 := by
      simp [y, mixedDirectionIndex_mark, read]
    simp [hb, hy]
  let F := fun (a : Option (Fin dim)) (_ : Fin 1) (y : Fin l → ℝ) =>
    projectiveNorm (projectPoint E f (exp (basis (lift a (complexify y))))) i
  obtain ⟨c,cap,hc,_,hh⟩ := option_site_geometry F hd (fun a _ =>
    lift_projective_count hexp hs basis.symm hd (lift a) (hsur a) f i hi)
  filter_upwards [grid_margin h l ((dim+1)*1) power (by omega) c cap hc] with b hb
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
  obtain ⟨ha,hu⟩ := hballs eta S he hle hbox (fun y hy a => by
    simpa only [F, lift, mixedSourceLift_apply] using hf y hy a 0) x hx
  exact ⟨fun l => (ha l).mono (Metric.closedBall_subset_closedBall hρ),
    fun y hy l => (hu y (Metric.closedBall_subset_closedBall hρ hy) l).trans hw⟩

end Q484.ChartPhysical


