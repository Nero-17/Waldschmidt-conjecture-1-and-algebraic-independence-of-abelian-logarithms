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

theorem chainCharacterPolynomial {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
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
    ∀
      {Y Λ : Type} (z : Y → σ → ℂ) (y : Y → Option (Fin n) → fieldRows E.total ℂ)
      (hy : ∀ x a, (y x a).toMul.left (⊥ : PrimeSpectrum ℂ) ∈
        E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ),
      (∀ x a k, z x (.inr (a,k)) = ambientEval _ (y x a).toMul (hy x a)
        (totalCoords E hU δ s hs (localizedFamily δ p w) k)) →
      (∀ x a, 4 * eta ≤ ‖frame coord (ambientEval U ((y x a).toMul ≫ E.projection)
        (A.variety.left.basicOpen_le δ (hy x a)))‖) →
      (∀ x k, ‖z x k‖ ≤ R^w₀) →
    ∀ (freq : Λ → Option (Fin n) → Fin n → ℤ) (shift : Λ → ℂ)
      (ix : Λ → Fin l) (emb₀ : Λ → Option (Fin n) → Fin n → Fin l)
      (H : Λ → Option (Fin n) → (Fin n → ℂ) →ₗ[ℂ] ℂ),
      (∀ a i y, H a i (periodMatrix e t *ᵥ y) =
        2 * Real.pi * Complex.I * ∑ k, (freq a i k : ℂ) * y k) →
      (∀ u a k, ‖(freq u a k : ℂ)‖ ≤ L*m j) → (∀ u, ‖shift u‖ ≤ L*m j) →
    ∃ (poly : Λ → MvPolynomial σ ℂ) (cost A₀ : ℝ),
      (∀ a, (poly a).totalDegree + M ≤ D) ∧
      (∀ a v, (∀ k, ‖v k‖ = 1) → ‖eval v (poly a)‖ ≤ Real.exp (amp*M)) ∧
      (∀ a x, ‖eval (z x) (poly a) - ∏ i, character e exp (freq a i) (y x i)‖ ≤ cost*(1/2:ℝ)^M) ∧
      (∀ a, 8 * (‖shift a‖ * R^w₀) ≤ (M:ℝ)) ∧
      (∀ a, 2 / (2:ℝ)^bits * (((D:ℝ)+1)^Fintype.card σ * (R^w₀)^D) +
        (cost * Real.exp (‖shift a‖ * R^w₀) + 2*A₀) * (1/2:ℝ)^M ≤ (1/2:ℝ)^(M/2)) ∧
      (∀ a, Real.exp (2 * ‖shift a‖ + ∑ j,
        ‖characterDirection (H a) (shift a) (ix a) (emb₀ a) (Pi.single j 1)‖) ≤ A₀) := by
  intro U hU coord σ
  obtain ⟨u,hu,hbase,hsect,hgrowth⟩ :=
    restrict_character E e exp hexp onto ker emb i he q hq s hs externalFW
  unfold SectionBounds at hb
  obtain ⟨D₀,d₀,P,Q,hbnd⟩ := @hb (inferInstance : Algebra K ℂ)
  have hP := hbnd.1
  have hQ := hbnd.2.1
  obtain ⟨c,a₂,a₁,C₀,C₁,hC₀,hC₁,hfw⟩ :=
    fwTotal E e exp onto ker t u hu hU δ s hs hbase coord p w hbnd hsect hgrowth
  let amp := ((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q) + 2)
  have ha : 0 ≤ amp := by have := Real.log_nonneg hQ; unfold amp; positivity
  let deg := (n+1)*(D₀+d₀+2)+2
  refine ⟨deg,amp,ha,?_⟩
  filter_upwards [hfw] with b hfw'
  intro w₀
  filter_upwards [eventually_ge_atTop b,eventually_ge_atTop w₀,eventually_ge_atTop (b*c),
    eventually_ge_atTop (b*a₂),eventually_ge_atTop (b*a₁)] with d hb' hw hc h₂ h₁
  let M := fun j => ⌈(m j:ℝ)*smoothR (m j)^((d+1:ℕ):ℝ)⌉₊
  have hm := letterCutoff h b (a := 0) (s := ((d+1:ℕ):ℝ)) le_rfl (by positivity)
  simp only [precision,mul_zero,Real.rpow_zero,mul_one] at hm
  obtain ⟨C,hC,hj⟩ := hfw' _ M (smooth_top.comp h.m_top) hm
  obtain ⟨G,hG,hf⟩ := chainCharacterScale e t u l h (α:=0) le_rfl
    (Module.finrank K (lieSpace A.variety A.origin)) b w₀ c a₂ a₁ d hb' hw hc h₂ h₁ hC₀ hC₁ hC hP hQ hL
  simp only [precision,mul_zero,Real.rpow_zero,mul_one] at hf
  filter_upwards [hj,hf,h.m_top.eventually (eventually_ge_atTop 1)] with j hgrid hbudget hm1
  intro R eta M₀ D bits Y Λ z y hy hz hframe hw' freq shift ix emb₀ H hper hfr hshift
  have hm' : (1:ℝ) ≤ m j := by exact_mod_cast hm1
  have hL' := one_le_mul_of_one_le_of_one_le hL hm'
  obtain ⟨hmass,hdir,hbound,hsmall,hδ,herr⟩ := hbudget D (Fintype.card σ) ix emb₀ H freq shift
    (L*m j) hL' le_rfl hper hfr hshift
  choose polys hdeg hpoly happ using fun a => hgrid (σ := σ) (fun i k => .inr (i,k))
    (freq a) (L*m j) hL' (hfr a) (H a) (hper a)
    z (fun x i => (y x i).toMul) hy (R^w₀) hz hframe
    (fun x i k => hw' x (.inr (i,.inr k))) (hsmall a)
  simp only [Fintype.card_option,Fintype.card_fin] at hdeg hpoly happ
  let B₀ := C * (M j : ℝ)^(Module.finrank K (lieSpace A.variety A.origin)) *
    Real.exp (C * (L*m j) * (eta ^ c)⁻¹)
  let T₀ := Real.exp (C₀ * (L*m j) * (eta ^ a₂)⁻¹) + B₀ * eta⁻¹ * (1/2 : ℝ)^(M j)
  let cost := ((n+1 : ℕ) : ℝ) * (B₀ * eta⁻¹) * T₀ ^ (n+1) * Real.exp (G*m j * R^w₀) +
    2 * Real.exp (C₁ * (L*m j) * (eta ^ a₁)⁻¹) ^ (n+1)
  refine ⟨polys,cost,Real.exp (G*m j),fun a => characterDegree (hdeg a),
    fun a v hv => (hpoly a v hv).trans (hbound a),?_,hδ,herr,fun a => Real.exp_le_exp.mpr (hdir a)⟩
  intro a x
  refine (happ a x).trans ?_
  change ((↑(n+1 : ℕ) : ℝ) * (B₀ * eta⁻¹) * T₀ ^ (n+1) * Real.exp (_ * R^w₀) + _) * _ ≤ _
  have hr : 0 < R := smoothR_pos _
  have he : 0 < eta := by unfold eta; positivity
  have hb₀ : 0 ≤ B₀ := by unfold B₀; positivity
  have ht₀ : 0 ≤ T₀ := by unfold T₀; positivity
  unfold cost
  gcongr <;> first | exact hmass a | exact le_rfl
end Q484.JointCrystal
#print axioms Q484.JointCrystal.chainCharacterPolynomial

