import Q484.SingleCrystal.ChainCharacterPolynomial
import Q484.SingleCrystal.ChainCharacterScale
import Q484.ChartPhysical.MixedSourceRound
import Q484.ChartPhysical.MixedSourceFrequency
import Q484.ChartFull.Scaled
import Q484.ChartFull.RoundPhase
import Q484.ChartFull.External
import Q484.PositiveSection.LetterFamily
import Q484.Readout.LetterCutoff
import Q484.Readout.CharacterBounds
import Q484.Readout.CharacterBudget

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.JointCrystal
open Q484.ChartPhysical
open Q484.ChartFull
open Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem chainCharacterGrid {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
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
    (l : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    let U := emb ⁻¹ᵁ U K i
    let hU := (affine_U K i).preimage emb
    let coord := fun k => q (X k)
    let σ := Unit ⊕ (Option (Fin n) × ((BIdx ⊕ CIdx ⊕ Unit) ⊕ Fin E.degree))
    ∃ (deg : ℕ) (amp : ℝ), 0 ≤ amp ∧ ∀ᶠ b : ℕ in atTop, ∀ (w₀ : ℕ), ∀ᶠ d : ℕ in atTop, ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let eta := (R^b)⁻¹
    let M := ⌈(m j:ℝ) * R^((d+1:ℕ):ℝ)⌉₊
    let D := deg * (M+1)
    let bits := D * (Fintype.card σ + w₀ * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1
    ∀ {M₀ Λ : Type} {N : ℕ} [NeZero N] (bad : M₀ → Finset (FullGrid (Fin n) N))
      (mark : Λ → M₀) (u : M₀ → lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
      (ix : M₀ → Fin l) (emb₀ : M₀ → Option (Fin n) → Fin n ↪ Fin l)
      (r₀ : ℝ) (_ : 0 < r₀) (_ : r₀ ≤ 1)
      (z : M₀ → FullGrid (Fin n) N → (Fin l → ℂ) → σ → ℂ),
    let y := fun a (x : FullGrid (Fin n) N) (v : Fin l → ℂ) j =>
      exp (t.symm (gridLog e t (u a) x j)) +
        exp (t.symm (fun b => (r₀ : ℂ) * v (emb₀ a j b)))
    (∀ a x, x ∉ bad a → ∀ v, (∀ j, ‖v j‖ = 1) → ∀ j,
      ∃ hy : (y a x v j).toMul.left (⊥ : PrimeSpectrum ℂ) ∈
        E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ,
      (∀ k, z a x v (.inr (j,k)) = ambientEval _ (y a x v j).toMul hy
        (totalCoords E hU δ s hs (localizedFamily δ p w) k)) ∧
      4 * eta ≤ ‖frame coord (ambientEval U ((y a x v j).toMul ≫ E.projection)
        (A.variety.left.basicOpen_le δ hy))‖) →
    (∀ a x, x ∉ bad a → ∀ v, (∀ j, ‖v j‖ = 1) → ∀ k, ‖z a x v k‖ ≤ R^w₀) →
    ∀ (freq : Λ → Option (Fin n) → Fin n → ℤ) (shift : Λ → ℂ)
      (a₀ : Λ → ℤ) (J : ℕ)
      (H : Λ → Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ),
      (∀ a i y, H a i (periodMatrix e t *ᵥ y) =
        2 * Real.pi * Complex.I * ∑ k, (freq a i k : ℂ) * y k) →
      (∀ u a k, ‖(freq u a k : ℂ)‖ ≤ L*m j) → (∀ u, ‖shift u‖ ≤ L*m j) →
    (∀ a, H a none (t (u (mark a))) = 2 * Real.pi * Complex.I * a₀ a + shift a) →
    ∃ (poly : Λ → MvPolynomial σ ℂ) (cost A₀ : ℝ),
      (∀ a, (poly a).totalDegree + M ≤ D) ∧
      (∀ a v, (∀ k, ‖v k‖ = 1) → ‖eval v (poly a)‖ ≤ Real.exp (amp*M)) ∧
      (∀ a x, x ∉ bad (mark a) → ∀ v, (∀ j, ‖v j‖ = 1) → ‖eval (z (mark a) x v) (poly a) - ∏ i, character e exp (freq a i) (y (mark a) x v i)‖ ≤ cost*(1/2:ℝ)^M) ∧
      (∀ a, 8 * (‖shift a‖ * R^w₀) ≤ (M:ℝ)) ∧
      (∀ a, 2 / (2:ℝ)^bits * (((D:ℝ)+1)^Fintype.card σ * (R^w₀)^D) +
        (cost * Real.exp (‖shift a‖ * R^w₀) + 2*A₀) * (1/2:ℝ)^M ≤ (1/2:ℝ)^(M/2)) ∧
      (∀ a x, x ∉ bad (mark a) → ∀ v, (∀ j, ‖v j‖ = 1) →
        ‖∏ i, character e exp (freq a i) (y (mark a) x v i)‖ ≤ A₀) ∧
      (∀ a i j, ‖shiftedJet (jetIndices l J) (Equiv.refl _) 1
        (stationJetCoeff (fun x : FullGrid (Fin n) N =>
          Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue (a₀ a) (freq a) x).val / N))
          (fun _ => fun j => characterDirection (H a) (shift a) (ix (mark a))
            (fun i => emb₀ (mark a) i) (Pi.single j 1))) i j‖ ≤ A₀) := by
  intro U hU coord σ
  obtain ⟨deg,amp,ha,hb₀⟩ := chainCharacterPolynomial E e exp hexp onto ker t emb i he hi q hq s hs
    externalFW δ p w hb h l hL
  refine ⟨deg,amp,ha,?_⟩
  filter_upwards [hb₀] with b hb'
  intro w₀
  filter_upwards [hb' w₀] with d hd
  filter_upwards [hd] with j hj
  intro R eta M D bits M₀ Λ N _ bad mark u ix emb₀ r₀ hr hr' z y hgeo hz freq shift a₀ J H hper hfr hδ hmark
  let T := {p : M₀ × FullGrid (Fin n) N × (Fin l → ℂ) // p.2.1 ∉ bad p.1 ∧ ∀ j, ‖p.2.2 j‖ = 1}
  let Z := fun p : T => z p.val.1 p.val.2.1 p.val.2.2
  let Y := fun p : T => y p.val.1 p.val.2.1 p.val.2.2
  have hg := fun p : T => hgeo p.val.1 p.val.2.1 p.property.1 p.val.2.2 p.property.2
  choose hy hproof using hg
  obtain ⟨poly,cost,A₀,hdeg,hbound,happ,hsmall,herr,hmax⟩ := hj Z Y hy
    (fun p i => (hproof p i).1) (fun p i => (hproof p i).2)
    (fun p => hz p.val.1 p.val.2.1 p.property.1 p.val.2.2 p.property.2)
    freq shift (ix ∘ mark) (fun a i => emb₀ (mark a) i) H hper hfr hδ
  have hc := fun a => characterBounds (N:=N) e exp ker t (u (mark a)) (H a) (freq a) (a₀ a) (shift a)
    (hper a) (hmark a) (ix (mark a)) (emb₀ (mark a)) r₀ hr hr' (jetIndices l J) (Equiv.refl _) 1
  exact ⟨poly,cost,A₀,hdeg,hbound,fun a x hx v hv => happ a ⟨(mark a,x,v),hx,hv⟩,
    hsmall,herr,fun a x _ v hv => ((hc a).1 x v hv).trans (hmax a),
    fun a i j => ((hc a).2 i j).trans (hmax a)⟩
end Q484.JointCrystal
#print axioms Q484.JointCrystal.chainCharacterGrid

