import Q484.ChartPhysical.MixedSourceSamples
import Q484.ChartPhysical.MixedSourcePhaseBound
import Q484.ChartPhysical.MixedSourceAbsorb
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
theorem mixedSourceModes {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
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
    (v : Fin n ⊕ T → ℂ) (target : ℝ) :
    let U := emb ⁻¹ᵁ U K i
    let hU := (affine_U K i).preimage emb
    let coord := fun k => q (X k)
    let σ := Unit ⊕ (Option (Fin dim) × ((BIdx ⊕ CIdx ⊕ Unit) ⊕ Fin E.degree))
    let C := receivingRegular E _ (totalCoords E hU δ s hs (localizedFamily δ p w)) hx
    let dir := mixedDirectionIndex bix ιe
    let y := fun (x : Fin l → ℂ) a => exp (e (x ∘ mixedBlock bix dir a) +
      if a = none then x (dir.symm (.inl ())) • mark else 0)
    let z := mixedSourceGenerators (E := E) bix ιe exp e mark C
    ∀ᶠ b : ℕ in atTop, ∀ (w₀ : ℕ), ∀ᶠ d : ℕ in atTop, ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let eta := (R^b)⁻¹
    ∃ bits : ℕ, (bits:ℝ) ≤ (m j:ℝ)*R^(d+3) ∧
    ∀ {F : Type} [Field F] (ρ : F →+* ℂ) (im : F) (him : ρ im = Complex.I)
      (S : Set (Fin l → ℂ)),
      (∀ x ∈ S, ‖x‖ ≤ 2) →
      (∀ x ∈ S, ∀ a, ∃ hy : (y x a).toMul.left (⊥ : PrimeSpectrum ℂ) ∈
        E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ,
        4 * eta ≤ ‖frame coord (ambientEval U ((y x a).toMul ≫ E.projection)
          (A.variety.left.basicOpen_le δ hy))‖) →
      (∀ x ∈ S, ∀ k, ‖z x k‖ ≤ R^w₀) →
    ∃ poly : BoundedFrequency l (m j) → MvPolynomial σ F, ∀ u, ((poly u).totalDegree:ℝ) ≤ (m j:ℝ)*R^(d+3) ∧
      (∀ a, ∃ l t : ℤ, (2 : F) ^ bits * (poly u).coeff a = (l : F) + (t : F) * im) ∧
      (∀ τ : F →+* ℂ, Real.log (1 + ∑ a ∈ (poly u).support, ‖τ ((poly u).coeff a)‖) ≤ (m j:ℝ)*R^(d+3)) ∧
      ∀ x ∈ S, ‖eval (z x) (MvPolynomial.map ρ (poly u)) *
        Complex.exp (sourceTorusLinear ιe (sourceTorusFreq ιe u) v x) *
        Complex.exp (pureTorusPhase bix ιe u x) -
        Complex.exp (sourceModeLinear u x)‖ ≤ (1/2:ℝ)^⌈(m j:ℝ)*R^target⌉₊ := by
  intro U hU coord σ C dir y z
  obtain ⟨L,hL,hall⟩ := mixedSourcePhaseBound bix ιe e mark v
  filter_upwards [mixedSourceSamples E e exp hexp onto ker t emb i he hi q hq s hs externalFW
    δ p w hb h bix ιe mark hx hL] with b hb'
  intro w₀
  filter_upwards [hb' w₀, eventually_ge_atTop ⌈target⌉₊] with d hd hdt
  have htr : target ≤ d := (Nat.le_ceil target).trans (Nat.cast_le.mpr hdt)
  filter_upwards [hd,mixedSourceAbsorb h L hL target d htr] with j hj hsmall
  intro R eta
  obtain ⟨bits,hbits,happrox⟩ := hj
  refine ⟨bits,hbits,?_⟩
  intro F _ ρ im him S hS hsite hw
  obtain ⟨poly,hpoly⟩ := happrox ρ im him S hS hsite hw
    (sourceVectorFreq (m := m j) bix ιe) (sourceMarkCorrection bix ιe e mark v)
    (fun a => (hall (m j) a).1) (fun a => (hall (m j) a).2.1)
  refine ⟨poly,fun a => ⟨(hpoly a).1,(hpoly a).2.1,(hpoly a).2.2.1,?_⟩⟩
  intro x hxs
  have hr := (hpoly a).2.2.2 x hxs
  have he := mixedSourcePhase bix ιe e exp ker mark v a x
  dsimp only at he
  rw [← he, ← sub_mul, ← sub_mul, mul_assoc, norm_mul]
  exact (mul_le_mul hr ((hall (m j) a).2.2 x (hS _ hxs)) (norm_nonneg _) (by positivity)).trans hsmall

#print axioms mixedSourceModes
end Q484.ChartPhysical
