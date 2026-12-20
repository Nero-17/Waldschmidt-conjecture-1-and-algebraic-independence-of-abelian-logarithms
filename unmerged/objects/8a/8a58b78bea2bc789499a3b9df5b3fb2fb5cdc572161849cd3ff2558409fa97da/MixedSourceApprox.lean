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
namespace Q484.ChartPhysical
open Q484.ChartFull
open Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem mixedSourceApprox {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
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
    (dim : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    let U := emb ⁻¹ᵁ U K i
    let hU := (affine_U K i).preimage emb
    let coord := fun k => q (X k)
    let σ := Unit ⊕ (Option (Fin dim) × ((BIdx ⊕ CIdx ⊕ Unit) ⊕ Fin E.degree))
    ∀ᶠ b : ℕ in atTop, ∀ (w₀ : ℕ), ∀ᶠ d : ℕ in atTop, ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let eta := (R^b)⁻¹
    let M := ⌈(m j:ℝ) * R^((d+1:ℕ):ℝ)⌉₊
    ∃ bits : ℕ, (bits:ℝ) ≤ (m j:ℝ)*R^(d+3) ∧
    ∀ {F : Type} [Field F] (ρ : F →+* ℂ) (im : F) (him : ρ im = Complex.I)
      {Y Λ : Type} (z : Y → σ → ℂ) (y : Y → Option (Fin dim) → fieldRows E.total ℂ)
      (hy : ∀ x a, (y x a).toMul.left (⊥ : PrimeSpectrum ℂ) ∈
        E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ),
      (∀ x a k, z x (.inr (a,k)) = ambientEval _ (y x a).toMul (hy x a)
        (totalCoords E hU δ s hs (localizedFamily δ p w) k)) →
      (∀ x a, 4 * eta ≤ ‖frame coord (ambientEval U ((y x a).toMul ≫ E.projection)
        (A.variety.left.basicOpen_le δ (hy x a)))‖) →
      (∀ x k, ‖z x k‖ ≤ R^w₀) →
    ∀ (freq : Λ → Option (Fin dim) → Fin n → ℤ) (shift : Λ → ℂ),
      (∀ u a k, ‖(freq u a k : ℂ)‖ ≤ m j) → (∀ u, ‖shift u‖ ≤ L*m j) →
      (∀ u x, ‖∏ a, character e exp (freq u a) (y x a)‖ ≤ Real.exp (L*m j)) →
    ∃ poly : Λ → MvPolynomial σ F, ∀ u, ((poly u).totalDegree:ℝ) ≤ (m j:ℝ)*R^(d+3) ∧
      (∀ a, ∃ l t : ℤ, (2 : F) ^ bits * (poly u).coeff a = (l : F) + (t : F) * im) ∧
      (∀ τ : F →+* ℂ, Real.log (1 + ∑ a ∈ (poly u).support, ‖τ ((poly u).coeff a)‖) ≤ (m j:ℝ)*R^(d+3)) ∧
      ∀ x, ‖eval (z x) (MvPolynomial.map ρ (poly u)) -
        (∏ a, character e exp (freq u a) (y x a)) *
        Complex.exp (eval (z x) (additiveCorrection (shift u)))‖ ≤ (1/2:ℝ)^(M/2) := by
  intro U hU coord σ
  obtain ⟨u,hu,hbase,hsect,hgrowth⟩ :=
    restrict_character E e exp hexp onto ker emb i he q hq s hs externalFW
  unfold SectionBounds at hb
  obtain ⟨D₀,d₀,P,Q,hbnd⟩ := @hb (inferInstance : Algebra K ℂ)
  have hP := hbnd.1
  have hQ := hbnd.2.1
  obtain ⟨c,a₂,a₁,C₀,C₁,hC₀,hC₁,hfw⟩ :=
    fwTotal E e exp onto ker t u hu hU δ s hs hbase coord p w hbnd hsect hgrowth
  obtain ⟨G,hG,hfreq⟩ := mixedSourceFrequency e t u dim
  have hmax : 1 ≤ max G L := hG.trans (le_max_left _ _)
  filter_upwards [hfw] with b hfw'
  intro w₀
  filter_upwards [eventually_ge_atTop b,eventually_ge_atTop w₀,eventually_ge_atTop (b*c),
    eventually_ge_atTop (b*a₂),eventually_ge_atTop (b*a₁)] with d hb' hw hc h₂ h₁
  let M := fun j => ⌈(m j:ℝ)*smoothR (m j)^((d+1:ℕ):ℝ)⌉₊
  have hm := letterCutoff h b (a := 0) (s := ((d+1:ℕ):ℝ)) le_rfl (by positivity)
  simp only [precision,mul_zero,Real.rpow_zero,mul_one] at hm
  obtain ⟨C,hC,hj⟩ := hfw' _ M (smooth_top.comp h.m_top) hm
  let A₀ := ((↑(dim+1 : ℕ) : ℝ) * (3 + Real.log Q) + 2)
  have ha : 0 ≤ A₀ := by have := Real.log_nonneg hQ; unfold A₀; positivity
  let Cdeg := (dim+1)*(D₀+d₀+2)+2
  have hf := letterScale h (α := 0) le_rfl dim (Module.finrank K (lieSpace A.variety A.origin))
    b w₀ c a₂ a₁ d hb' hw hc h₂ h₁ hC₀ hC₁ hC hP hQ hmax
  simp only [precision,mul_zero,Real.rpow_zero,mul_one] at hf
  filter_upwards [hj,hf,mixedSourceRoundScale (σ := σ) h Cdeg w₀ d ha (zero_le_one.trans hL),
    h.m_top.eventually (eventually_ge_atTop 1)] with j hgrid hbudget hscaled hm1
  intro R eta M₀
  let D := Cdeg*(M j+1)
  let bits := D*(Fintype.card σ+w₀*⌈Real.logb 2 R⌉₊)+1+M j/2+1
  obtain ⟨hbits,hscale⟩ := hscaled
  refine ⟨bits,hbits,?_⟩
  intro F _ ρ im him Y Λ z y hy hz hframe hw' freq shift hfr hshift hnorm
  have hm' : (1:ℝ) ≤ m j := by exact_mod_cast hm1
  have hLm := mul_le_mul_of_nonneg_right (le_max_right G L) (Nat.cast_nonneg (α := ℝ) (m j))
  let H := fun a i => frequencyForm e t (freq a i)
  let mass := fun a => ∑ h, ∑ k,
    ‖(H a h).comp ((e.trans t).toLinearMap.comp u) (Pi.single k 1)‖
  have hbgt := fun a => hbudget D (Fintype.card σ) (shift a) (m j) (mass a) (L*m j)
    hm' (le_mul_of_one_le_left (Nat.cast_nonneg _) hmax)
    ((hfreq (m j) (freq a) (hfr a)).trans (mul_le_mul_of_nonneg_right (le_max_left G L) (Nat.cast_nonneg _)))
    ((hshift a).trans hLm) hLm
  choose polys hdeg hpoly happ using fun a => hgrid (σ := σ) (fun i k => .inr (i,k))
    (freq a) (m j) hm' (hfr a) (H a) (fun i => frequency_form e t (freq a i))
    z (fun x i => (y x i).toMul) hy (R^w₀) hz hframe
    (fun x i k => hw' x (.inr (i,.inr k))) (hbgt a).1
  simp only [Fintype.card_option,Fintype.card_fin] at hdeg hpoly happ
  let f := fun a x => ∏ i, character e exp (freq a i) (y x i)
  let B₀ := C * (M j : ℝ)^(Module.finrank K (lieSpace A.variety A.origin)) *
    Real.exp (C * (m j:ℝ) * (eta ^ c)⁻¹)
  let T₀ := Real.exp (C₀ * (m j:ℝ) * (eta ^ a₂)⁻¹) + B₀ * eta⁻¹ * (1/2 : ℝ)^(M j)
  let err := fun a => ((dim+1 : ℕ) : ℝ) * (B₀ * eta⁻¹) * T₀ ^ (dim+1) * Real.exp (mass a * R^w₀) +
    2 * Real.exp (C₁ * (m j:ℝ) * (eta ^ a₁)⁻¹) ^ (dim+1)
  refine hscale ρ im him polys (fun a => additiveCorrection (shift a))
    (fun a => phaseDegree (shift a) (characterDegree (hdeg a)))
    (fun a v hv => (hpoly a v hv).trans (hbgt a).2.2.2.1)
    (fun a => phaseNorm (hshift a)) z f err ?_
  intro a x
  exact phaseBudget (polys a) (shift a) (M j) bits D (z x) (f a x)
    (hw' x) (happ a x) (hbgt a).2.1 (hbgt a).2.2.1 (hnorm a x)

#print axioms mixedSourceApprox
end Q484.ChartPhysical
