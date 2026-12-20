import Q484.ChartPhysical.MixedSourceModes
import Q484.ChartPhysical.MixedSourceInterior
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.ChartPhysical
open Q484.ChartFull
open Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open Q484.ReceivingFull Q484.Main Q484.Mixed
open Q484.CompareFull Q484.QuantTheta
open Q484.Tubes Q484.FourierCut
theorem mixedSourceGrid {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n r : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb] (i : Fin r)
    (he : emb ≫ projection (Fin r) K = A.variety.hom)
    (hi : pointSupport A.variety A.origin ∈ emb ⁻¹ᵁ U K i)
    (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    (hq : ∀ a, q a = emb.app (U K i) (chartEquiv K i a))
    (s : (emb ⁻¹ᵁ U K i).toScheme ⟶ E.total.left)
    (hs : s ≫ E.projection.left = (emb ⁻¹ᵁ U K i).ι)
    (externalFW : characterSection84 E emb i q)
    {BIdx CIdx : Type} (δ : Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    (p : BIdx → Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    (w : CIdx → Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    (hb : SectionBounds K (fun k => q (X k)) p w δ)
    
    [Fintype BIdx] [Fintype CIdx] {m aux : ℕ → ℕ} (h : PaperScale m aux)
    {dim l : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    {base : fieldSource K ⟶ E.total}
    (hx : pointSupport E.total base ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ)
    {power : ℕ} (hp : 2 ≤ power)
    (v : Fin n ⊕ T → ℂ) (target : ℝ) :
    let U := emb ⁻¹ᵁ U K i
    let hU := (affine_U K i).preimage emb
    let σ := Unit ⊕ (Option (Fin dim) × ((BIdx ⊕ CIdx ⊕ Unit) ⊕ Fin E.degree))
    let C := receivingRegular E _ (totalCoords E hU δ s hs (localizedFamily δ p w)) hx
    let z := mixedSourceGenerators (E := E) bix ιe exp e mark C
    ∀ᶠ b : ℕ in atTop, ∃ w₀ : ℕ, ∀ᶠ d : ℕ in atTop, ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let N := m j ^ power
    let rad := 1 / R^(b+1)
    let eta := 8 * (R^b)⁻¹
    0 < N ∧ 0 < rad ∧ 0 < eta ∧ 1 ≤ R^w₀ ∧ ∀ [NeZero N],
    ∃ (bits : ℕ) (bad : Finset (FullGrid (Fin n ⊕ T) N)) (Ω : Set (Fin l → ℝ)),
      (bits:ℝ) ≤ (m j:ℝ)*R^(d+3) ∧
      bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n ⊕ T) N) ∧
      (∀ y ∉ bad, 3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (fullGridEquiv _ N y ∘ ιe)) Ωᶜ) ∧
      (∀ t ∈ Ω, ∀ a, eta ≤ t a ∧ t a ≤ 1-eta) ∧
      generatorBalls z Ω eta rad (R^w₀) ∧
      (∀ y ∉ bad, ∀ x ∈ Metric.closedBall
        (complexify (Q484.FourierCut.gridPoint (fullGridEquiv _ N y ∘ ιe))) rad,
        ∀ a, AnalyticAt ℂ (fun u => z u a) x) ∧
      (∀ y ∉ bad,
        let c := complexify (Q484.FourierCut.gridPoint (fullGridEquiv _ N y ∘ ιe))
        let dir := mixedDirectionIndex bix ιe
        mixedKeep C (fun a : Option (Fin dim) => exp (e (c ∘ mixedBlock bix dir a) +
          if a = none then c (dir.symm (.inl ())) • mark else 0))) ∧
    ∀ {F : Type} [Field F] (ρ : F →+* ℂ) (im : F) (him : ρ im = Complex.I),
    ∃ poly : BoundedFrequency l (m j) → MvPolynomial σ F, ∀ u, ((poly u).totalDegree:ℝ) ≤ (m j:ℝ)*R^(d+3) ∧
      (∀ a, ∃ l t : ℤ, (2 : F) ^ bits * (poly u).coeff a = (l : F) + (t : F) * im) ∧
      (∀ τ : F →+* ℂ, Real.log (1 + ∑ a ∈ (poly u).support, ‖τ ((poly u).coeff a)‖) ≤ (m j:ℝ)*R^(d+3)) ∧
      ∀ y ∉ bad, ∀ x ∈ Metric.closedBall
        (complexify (Q484.FourierCut.gridPoint (fullGridEquiv _ N y ∘ ιe))) rad,
        ‖eval (z x) (MvPolynomial.map ρ (poly u)) *
        Complex.exp (sourceTorusLinear ιe (sourceTorusFreq ιe u) v x) *
        Complex.exp (pureTorusPhase bix ιe u x) -
        Complex.exp (sourceModeLinear u x)‖ ≤ (1/2:ℝ)^⌈(m j:ℝ)*R^target⌉₊ := by
  intro U hU σ C z
  filter_upwards [mixedSourceModes E e exp hexp onto ker t emb i he hi q hq s hs externalFW
    δ p w hb h bix ιe mark hx v target,
    mixedSourceInterior E e exp hexp onto emb i he hi q hq s hs δ p w h bix ιe mark hx hp]
    with b hb' hi'
  obtain ⟨w₀,hw⟩ := hi'
  refine ⟨w₀,?_⟩
  filter_upwards [hb' w₀] with d hd
  filter_upwards [hd,hw,(smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)] with j hj hc hr1
  intro R N rad eta
  obtain ⟨bits,hbits,happrox⟩ := hj
  have hr : 0 < R := smoothR_pos _
  refine ⟨hc.1, by unfold rad; positivity, by unfold eta; positivity, one_le_pow₀ hr1, ?_⟩
  intro inst
  obtain ⟨bad,Ω,hcard,hsep,hbox,hballs,hgood⟩ := @hc.2.2.2 inst
  let S : Set (Fin l → ℂ) := {x | ∃ y ∉ bad, x ∈ Metric.closedBall
    (complexify (Q484.FourierCut.gridPoint (fullGridEquiv _ N y ∘ ιe))) rad}
  refine ⟨bits,bad,Ω,hbits,hcard,hsep,hbox,hballs,fun y hy x hxy => (hgood y hy x hxy).2.2.2,?_,?_⟩
  · intro y hy c dir a
    have hr0 : 0 ≤ rad := by unfold rad; positivity
    exact ((hgood y hy c (Metric.mem_closedBall_self hr0)).2.1 a).choose
  intro F _ ρ im him
  obtain ⟨poly,hpoly⟩ := happrox ρ im him S
    (by rintro x ⟨y,hy,hxy⟩; exact (hgood y hy x hxy).1)
    (by rintro x ⟨y,hy,hxy⟩; exact (hgood y hy x hxy).2.1)
    (by rintro x ⟨y,hy,hxy⟩; exact (hgood y hy x hxy).2.2.1)
  exact ⟨poly, fun a => ⟨(hpoly a).1,(hpoly a).2.1,(hpoly a).2.2.1,
    fun y hy x hxy => (hpoly a).2.2.2 x ⟨y,hy,hxy⟩⟩⟩

#print axioms mixedSourceGrid
end Q484.ChartPhysical
