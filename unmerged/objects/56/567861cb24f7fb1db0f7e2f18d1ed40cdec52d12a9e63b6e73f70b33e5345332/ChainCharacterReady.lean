import Q484.SingleCrystal.ChainCharacterGrid
import Q484.SingleCrystal.ChainGridCharacter
import Q484.SingleCrystal.ChainCharacterRate
import Q484.SingleCrystal.ChainGridRate
import Q484.SingleCrystal.ChainGridRadius
import Q484.ChartFull.TubeCenters
import Q484.Readout.MarkedTotalRows
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.JointCrystal
open Q484.ChartFull Q484.ChartPhysical
open Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

def chainCharacterReadyGoal {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n r : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (c : E.parameters (Fin n)) (good : chartGood c)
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
    (externalFW : characterSection84 E emb i q)
    (hb : SectionBounds K (fun k => q (X k)) p w δ)
    [Fintype BIdx] [Fintype CIdx]
    {base : fieldSource K ⟶ E.total}
    (hx : pointSupport E.total base ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ)
    {Idx : Type} [Fintype Idx] (g : A.variety.left ⟶ space Idx K) (i₀ : Idx)
    (hg : g ⁻¹ᵁ U K i₀ = A.variety.left.basicOpen δ)
    {M₀ : Type} [Fintype M₀] [Nonempty M₀] (u : M₀ → lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    {m aux : ℕ → ℕ} (h : PaperScale m aux) {k : ℕ} (hk : 0 < k)
    (l m₀ : ℕ) {M₁ : ℝ} (hM : 1 ≤ M₁) {L : ℝ} (hL : 1 ≤ L) :
 Prop :=
    let t := baseCoordinates ℂ c good
    let U := emb ⁻¹ᵁ U K i
    let hU := (affine_U K i).preimage emb
    let coord := fun k => q (X k)
    let σ := Unit ⊕ (Option (Fin n) × ((BIdx ⊕ CIdx ⊕ Unit) ⊕ Fin E.degree))
    let C := receivingRegular E _ (totalCoords E hU δ s hs (localizedFamily δ p w)) hx
    ∃ (deg : ℕ) (amp : ℝ), 0 ≤ amp ∧ ∀ᶠ b : ℕ in atTop, ∀ᶠ w₀ : ℕ in atTop, ∀ᶠ u₀ : ℕ in atTop, ∀ᶠ d : ℕ in atTop, ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let r₀ := 1 / R^u₀
    let eta := (R^b)⁻¹
    let N := m j ^ k
    let M := ⌈(m j:ℝ) * R^((d+1:ℕ):ℝ)⌉₊
    let J := m j * ⌈R⌉₊^(k+65)
    let D := deg * (M+1)
    let bits := D * (Fintype.card σ + w₀ * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1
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
    ((∀ a x ψ v, (∀ i, ‖v i‖ = 1) → ∀ i, ‖z a x ψ v i‖ ≤ rowHeight C (Q a) label x ψ * 2 ^ n) →
    ∀ {Λ : Type} (mark : Λ → M₀) (ix : M₀ → Fin l),
    ∀ (freq : Λ → Option (Fin n) → Fin n → ℤ) (shift : Λ → ℂ)
      (a₀ : Λ → ℤ)
      (H : Λ → Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ),
      (∀ a i y, H a i (periodMatrix e t *ᵥ y) =
        2 * Real.pi * Complex.I * ∑ k, (freq a i k : ℂ) * y k) →
      (∀ u a k, ‖(freq u a k : ℂ)‖ ≤ L*m j) → (∀ u, ‖shift u‖ ≤ L*m j) →
    (∀ a, H a none (t (u (mark a))) = 2 * Real.pi * Complex.I * a₀ a + shift a) →
    ∃ (poly : Λ → MvPolynomial σ ℂ) (cost A₀ : ℝ),
      (∀ a, (poly a).totalDegree + M ≤ D) ∧
      (∀ a v, (∀ k, ‖v k‖ = 1) → ‖eval v (poly a)‖ ≤ Real.exp (amp*M)) ∧
      (∀ a x, x ∉ bad (mark a) → ∀ v, (∀ j, ‖v j‖ = 1) → ‖eval (z (mark a) x τ v) (poly a) - ∏ i, character e exp (freq a i) (y (mark a) x v i)‖ ≤ cost*(1/2:ℝ)^M) ∧
      (∀ a, 8 * (‖shift a‖ * R^w₀) ≤ (M:ℝ)) ∧
      (∀ a, 2 / (2:ℝ)^bits * (((D:ℝ)+1)^Fintype.card σ * (R^w₀)^D) +
        (cost * Real.exp (‖shift a‖ * R^w₀) + 2*A₀) * (1/2:ℝ)^M ≤ (1/2:ℝ)^(M/2)) ∧
      (∀ a x, x ∉ bad (mark a) → ∀ v, (∀ j, ‖v j‖ = 1) →
        ‖∏ i, character e exp (freq a i) (y (mark a) x v i)‖ ≤ A₀) ∧
      (∀ a i j, ‖shiftedJet (jetIndices l J) (Equiv.refl _) 1
        (stationJetCoeff (fun x : FullGrid (Fin n) N =>
          Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue (a₀ a) (freq a) x).val / N))
          (fun _ => fun j => characterDirection (H a) (shift a) (ix (mark a))
            (fun i => emb₀ (mark a) i) (Pi.single j 1))) i j‖ ≤ A₀))
theorem chainCharacterReady {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n r : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (c : E.parameters (Fin n)) (good : chartGood c)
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
    (externalFW : characterSection84 E emb i q)
    (hb : SectionBounds K (fun k => q (X k)) p w δ)
    [Fintype BIdx] [Fintype CIdx]
    {base : fieldSource K ⟶ E.total}
    (hx : pointSupport E.total base ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ)
    {Idx : Type} [Fintype Idx] (g : A.variety.left ⟶ space Idx K) (i₀ : Idx)
    (hg : g ⁻¹ᵁ U K i₀ = A.variety.left.basicOpen δ)
    {M₀ : Type} [Fintype M₀] [Nonempty M₀] (u : M₀ → lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    {m aux : ℕ → ℕ} (h : PaperScale m aux) {k : ℕ} (hk : 0 < k)
    (l m₀ : ℕ) {M₁ : ℝ} (hM : 1 ≤ M₁) {L : ℝ} (hL : 1 ≤ L) :
    chainCharacterReadyGoal E e exp hexp onto ker c good emb i he hi q hq s hs δ p w externalFW hb hx g i₀ hg u h hk l m₀ hM hL := by
  unfold chainCharacterReadyGoal
  intro t U hU coord σ C
  have data := (chainCharacterGrid E e exp hexp onto ker t emb i he hi q hq s hs
    externalFW δ p w hb h l hL)
  let deg := data.choose
  let amp := data.choose_spec.choose
  have hrest := data.choose_spec.choose_spec
  have ha := hrest.1
  have run := hrest.2
  apply Exists.intro deg
  apply Exists.intro amp
  apply And.intro ha
  filter_upwards [run,chainGridCharacter E e exp hexp onto ker c good emb i q hq s hs δ p w hx g i₀ hg u h hk l m₀ hM] with b hpoly hgeom
  filter_upwards [hgeom] with w₀ hw
  filter_upwards [hw] with u₀ hu
  filter_upwards [hpoly w₀] with d hd

  filter_upwards [hd,hu] with j hj hgrid
  intro R r₀ eta N M J D bits
  rcases hgrid with ⟨hn,hr,hr',hw',hrw,hgood⟩
  refine ⟨hn,hr,hr',hw',hrw,?_⟩
  intro inst
  obtain ⟨bad,hcard,hsite⟩ := hgood
  refine ⟨bad,hcard,?_⟩
  intro F Ω _ _ _ _ _ _ _ _ Q label hi' ho hf hQ hl emb₀ z τ y ht
  obtain ⟨hrow,hkeep,hgeo⟩ := hsite Q label hi' ho hf hQ hl emb₀ z ht
  refine ⟨hrow,hkeep,?_⟩
  intro hz Λ mark ix freq shift a₀ H hper hfr hδ hmark
  exact hj bad mark u ix emb₀ r₀ hr hr' (fun a x => z a x τ) hgeo
    (fun a x hx v hv k => (hz a x τ v hv k).trans (hrow a x hx)) freq shift a₀ J H hper hfr hδ hmark
end Q484.JointCrystal
#print axioms Q484.JointCrystal.chainCharacterReady






