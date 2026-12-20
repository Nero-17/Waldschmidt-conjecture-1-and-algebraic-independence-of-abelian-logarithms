import Q484.SingleCrystal.ChainGridRate
import Q484.SingleCrystal.ChainGridRadius
import Q484.ChartFull.TubeCenters
import Q484.Readout.MarkedTotalRows
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.JointCrystal
open Q484.ChartFull
open Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem chainGridCharacter {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n r : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (c : E.parameters (Fin n)) (good : chartGood c)
    (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb] (i : Fin r)
    (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    (hq : ∀ a, q a = emb.app (U K i) (chartEquiv K i a))
    (s : (emb ⁻¹ᵁ U K i).toScheme ⟶ E.total.left)
    (hs : s ≫ E.projection.left = (emb ⁻¹ᵁ U K i).ι)
    {BIdx CIdx : Type} (δ : Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    (p : BIdx → Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    (w : CIdx → Γ(A.variety.left, emb ⁻¹ᵁ U K i))
    [Fintype BIdx] [Fintype CIdx]
    {base : fieldSource K ⟶ E.total}
    (hx : pointSupport E.total base ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ)
    {Idx : Type} [Fintype Idx] (g : A.variety.left ⟶ space Idx K) (i₀ : Idx)
    (hg : g ⁻¹ᵁ U K i₀ = A.variety.left.basicOpen δ)
    {M₀ : Type} [Fintype M₀] [Nonempty M₀] (u : M₀ → lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    {m aux : ℕ → ℕ} (h : PaperScale m aux) {k : ℕ} (hk : 0 < k)
    (l m₀ : ℕ) {M₁ : ℝ} (hM : 1 ≤ M₁) :
    let t := baseCoordinates ℂ c good
    let U := emb ⁻¹ᵁ U K i
    let hU := (affine_U K i).preimage emb
    let coord := fun k => q (X k)
    let σ := Unit ⊕ (Option (Fin n) × ((BIdx ⊕ CIdx ⊕ Unit) ⊕ Fin E.degree))
    let C := receivingRegular E _ (totalCoords E hU δ s hs (localizedFamily δ p w)) hx
    ∀ᶠ b : ℕ in atTop, ∀ᶠ w₀ : ℕ in atTop, ∀ᶠ u₀ : ℕ in atTop, ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let r₀ := 1 / R^u₀
    let eta := (R^b)⁻¹
    let N := m j ^ k
    0 < N ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ 1 ≤ R^w₀ ∧ r₀ ≤ 1 / (2 * M₁ * (R^w₀)^m₀) ∧
    ∀ [NeZero N], ∃ bad : M₀ → Finset (FullGrid (Fin n) N),
    (∀ a, (bad a).card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n) N)) ∧
    ∀ {F Ω : Type} [Field F] [Field Ω] [Algebra K F] [Algebra K Ω]
      [Algebra F Ω] [IsScalarTower K F Ω] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
      (Q : M₀ → fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
      (_ : Function.Injective label) (_ : ∀ y, N • y = 0 → ∃ v, label v = y)
      (_ : ∀ a, ∀ g : F ≃ₐ[K] F, g • (N • Q a) = N • Q a)
      (_ : ∀ a, towerPoints K Ω ℂ E.total (towerPoints K F Ω E.total (Q a)) = exp ((N : ℂ)⁻¹ • u a))
      (_ : ∀ v, towerPoints K Ω ℂ E.total (towerPoints K F Ω E.total (label v)) =
        periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N v)
      (emb₀ : M₀ → Option (Fin n) → Fin n ↪ Fin l)
      (z : M₀ → FullGrid (Fin n) N → (F →+* ℂ) → (Fin l → ℂ) → σ → ℂ),
    let τ := (conjugateEmbedding K F Ω 1).toRingHom
    let y := fun a (x : FullGrid (Fin n) N) (v : Fin l → ℂ) j =>
      exp (t.symm (gridLog e t (u a) x j)) +
        exp (t.symm (fun b => (r₀ : ℂ) * v (emb₀ a j b)))
    (∀ a x, chartKeep C (Q a) label x → ∀ (ψ : F →+* ℂ) (v : Fin l → ℂ) j i w,
      (∀ l, ‖v l‖ = 1) →
      sectionTube C c good ψ (gridBlock (Q a) label x j) (C.coord i)
        (fun l => (rowGridRadius C (Q a) label x ψ r₀ M₁ m₀ : ℂ) * v (emb₀ a j l)) w →
        z a x ψ v (.inr (j,i)) = w) →
    (∀ a x, x ∉ bad a → rowHeight C (Q a) label x τ * 2 ^ n ≤ R^w₀) ∧
    (∀ a x, x ∉ bad a → chartKeep C (Q a) label x) ∧
    (∀ a x, x ∉ bad a → ∀ v, (∀ j, ‖v j‖ = 1) → ∀ j,
      ∃ hy : (y a x v j).toMul.left (⊥ : PrimeSpectrum ℂ) ∈
        E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ,
      (∀ k, z a x τ v (.inr (j,k)) = ambientEval _ (y a x v j).toMul hy
        (totalCoords E hU δ s hs (localizedFamily δ p w) k)) ∧
      4 * eta ≤ ‖frame coord (ambientEval U ((y a x v j).toMul ≫ E.projection)
        (A.variety.left.basicOpen_le δ hy))‖) := by
  intro t U hU coord σ C
  choose B T r₃ hB hT centers using fun a => gridCentersPower hexp onto e c good (u a)
    emb i q hq hU δ g i₀ hg s hs p w hx h hk 41
  filter_upwards [Filter.eventually_all.mpr centers] with b hb
  have hr := fun a => chainGridRadius b m₀ (r₃ a) n (hB a) (hT a) hM (smooth_top.comp h.m_top)
  filter_upwards [Filter.eventually_all.mpr hr] with w₀ hw
  filter_upwards [Filter.eventually_all.mpr hw] with u₀ hu
  filter_upwards [Filter.eventually_all.mpr hu,Filter.eventually_all.mpr hb,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 2)] with j hj hc hr₂
  intro R r₀ eta N
  let a₀ : M₀ := Classical.arbitrary _
  obtain ⟨hr₀,hr₁,hW,hrW,_,_⟩ := hj a₀
  refine ⟨(hc a₀).1,hr₀,hr₁,hW,hrW,?_⟩
  intro inst
  choose bad hcard _ hgood using fun a => (hc a).2.2.2
  refine ⟨bad,fun a => chainGridRate hr₂ (hcard a),?_⟩
  intro F Ω _ _ _ _ _ _ _ _ Q label hinj ho hf hQ hl emb₀ z τ y ht
  have step := fun a => markedTotalRows hU δ s hs coord eta p w hx c good e exp hexp ker (u a)
    (Q a) label hinj ho (hf a) (hQ a) hl (bad a) (div_pos (hc a).2.1 (zero_lt_one.trans_le (hT a)))
    (le_max_left _ _) (hj a).2.2.2.2.2 hr₀ (hj a).2.2.2.2.1 hM hrW (emb₀ a) (z a) (ht a)
    (fun x h => (hgood a x h).1)
    (fun x h j k => ((hgood a x h).2 j k).trans (le_max_right _ _))
  refine ⟨fun a => (step a).1,fun a => (step a).2.1,?_⟩
  intro a x hxb v hv j
  obtain ⟨hy,hframe,hz⟩ := (step a).2.2 x hxb v hv j
  exact ⟨hy,hz,hframe⟩
#print axioms chainGridCharacter
end Q484.JointCrystal
