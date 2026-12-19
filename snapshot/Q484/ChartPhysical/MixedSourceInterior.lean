import Q484.ChartPhysical.MixedSourceFrame
import Q484.ChartPhysical.MixedSourceSites
import Q484.Geometry.ReceivingRegular
import Q484.Projection.ChartPullbackOpen
import Q484.Projection.Veronese
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.ChartPhysical
open Q484.FourierCut Q484.Tubes
open Q484.Scales Q484.PositiveSection Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open Q484.ReceivingFull Q484.Main Q484.Mixed
theorem mixedSourceInterior {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n r : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb] (i : Fin r)
    (he : emb ≫ projection (Fin r) K = A.variety.hom)
    (hi : pointSupport A.variety A.origin ∈ emb ⁻¹ᵁ U K i)
    (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    (hq : ∀ a, q a = emb.app (U K i) (chartEquiv K i a))
    (s : (emb ⁻¹ᵁ U K i).toScheme ⟶ E.total.left)
    (hs : s ≫ E.projection.left = (emb ⁻¹ᵁ U K i).ι)
    {BIdx CIdx : Type} (δ : Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    (p : BIdx → Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    (w : CIdx → Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    [Fintype BIdx] [Fintype CIdx] {m aux : ℕ → ℕ} (h : PaperScale m aux)
    {dim l : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    {base : fieldSource K ⟶ E.total}
    (hx : pointSupport E.total base ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ)
    {power : ℕ} (hp : 2 ≤ power) :
    let U₀ := emb ⁻¹ᵁ U K i
    let hU := (affine_U K i).preimage emb
    let coord := fun k => q (MvPolynomial.X k)
    let C := receivingRegular E _ (totalCoords E hU δ s hs (localizedFamily δ p w)) hx
    let dir := mixedDirectionIndex bix ιe
    let y := fun (x : Fin l → ℂ) a => exp (e (x ∘ mixedBlock bix dir a) +
      if a = none then x (dir.symm (.inl ())) • mark else 0)
    let z := mixedSourceGenerators (E := E) bix ιe exp e mark C
    ∀ᶠ b : ℕ in atTop, ∃ w₀ : ℕ, ∀ᶠ j in atTop,
      let R := smoothR (m j)
      let N := m j ^ power
      let eta := (R^b)⁻¹
      0 < N ∧ 0 < eta ∧ 8 * eta ≤ 1 ∧ ∀ [NeZero N],
      ∃ (bad : Finset (FullGrid (Fin n ⊕ T) N)) (S : Set (Fin l → ℝ)),
        bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n ⊕ T) N) ∧
        (∀ site ∉ bad, 3 * (8 * eta) ≤ Metric.infDist
          (Q484.FourierCut.gridPoint (fullGridEquiv _ N site ∘ ιe)) Sᶜ) ∧
        (∀ t ∈ S, ∀ a, 8 * eta ≤ t a ∧ t a ≤ 1 - 8 * eta) ∧
        generatorBalls z S (8 * eta) (1 / R^(b+1)) (R^w₀) ∧
        ∀ site ∉ bad, ∀ x ∈ Metric.closedBall
          (complexify (Q484.FourierCut.gridPoint (fullGridEquiv _ N site ∘ ιe))) (1 / R^(b+1)),
          ‖x‖ ≤ 2 ∧
          (∀ a, ∃ hy : (y x a).toMul.left (⊥ : PrimeSpectrum ℂ) ∈
            E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ,
            4 * eta ≤ ‖frame coord (ambientEval U₀ ((y x a).toMul ≫ E.projection)
              (A.variety.left.basicOpen_le δ hy))‖) ∧
          (∀ k, ‖z x k‖ ≤ R^w₀) ∧ (∀ k, AnalyticAt ℂ (fun t => z t k) x) := by
  intro U₀ hU coord C dir y z
  obtain ⟨d, form, hd, hform, hopen⟩ := basicOpen_pullback A.variety emb i δ
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨g, _, _, hg⟩ := Veronese.reembed A emb he form hform
  have hg' := hg.trans hopen
  have hne : g ⁻¹ᵁ U K none ≠ ⊥ := by
    rw [hg']
    have hmem : E.projection.left (pointSupport E.total base) ∈ A.variety.left.basicOpen δ := hx
    intro hh
    rw [hh] at hmem
    exact hmem
  have hne' : emb ⁻¹ᵁ U K i ≠ ⊥ := by
    intro hh
    rw [hh] at hi
    exact hi
  filter_upwards [mixed_source_sites_pair hexp onto bix ιe e mark emb i hne' g none hne h hp]
    with b hb
  obtain ⟨w₀, hw⟩ := mixed_source_frame hexp bix ιe e mark emb i q hq δ g none hg' C le_rfl h b
  refine ⟨w₀, ?_⟩
  filter_upwards [hb, hw] with j hj hf
  intro R N eta
  have heta : 0 < eta := by unfold eta R; exact inv_pos.mpr (pow_pos (smoothR_pos _) _)
  refine ⟨hj.1, heta, hj.2.2.1, ?_⟩
  intro inst
  obtain ⟨bad, S, hc, hdist, hbox, h₁, h₂⟩ := @hj.2.2.2 inst
  refine ⟨bad, S, hc, hdist, hbox, ?_, ?_⟩
  · intro t ht
    have hball := hf S hj.2.2.1 hbox h₁ h₂ t ht
    exact ⟨fun k x hx' => (hball x hx').2.2.1 k, fun x hx' => (hball x hx').2.1⟩
  intro site hsite x hx'
  have hsep := lt_of_lt_of_le (show 8 * eta < 3 * (8 * eta) by linarith) (hdist site hsite)
  obtain ⟨hnorm, hbound, han, hframe⟩ := hf S hj.2.2.1 hbox h₁ h₂ _ hsep x hx'
  exact ⟨hnorm, fun a => (hframe a).2.2, hbound, han⟩

end Q484.ChartPhysical
