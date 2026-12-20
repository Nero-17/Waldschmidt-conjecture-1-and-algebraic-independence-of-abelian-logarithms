import Q484.ChartPhysical.MixedSourceApprox
import Q484.ChartPhysical.MixedSourceBound
import Q484.ChartPhysical.MixedSourceGenerators
import Q484.Geometry.ReceivingRegular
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
theorem mixedSourceSamples {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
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
    {L : ℝ} (hL : 1 ≤ L) :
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
    let M := ⌈(m j:ℝ) * R^((d+1:ℕ):ℝ)⌉₊
    ∃ bits : ℕ, (bits:ℝ) ≤ (m j:ℝ)*R^(d+3) ∧
    ∀ {F : Type} [Field F] (ρ : F →+* ℂ) (im : F) (him : ρ im = Complex.I)
      {Λ : Type} (S : Set (Fin l → ℂ)),
      (∀ x ∈ S, ‖x‖ ≤ 2) →
      (∀ x ∈ S, ∀ a, ∃ hy : (y x a).toMul.left (⊥ : PrimeSpectrum ℂ) ∈
        E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ,
        4 * eta ≤ ‖frame coord (ambientEval U ((y x a).toMul ≫ E.projection)
          (A.variety.left.basicOpen_le δ hy))‖) →
      (∀ x ∈ S, ∀ k, ‖z x k‖ ≤ R^w₀) →
    ∀ (freq : Λ → Option (Fin dim) → Fin n → ℤ) (shift : Λ → ℂ),
      (∀ u a k, ‖(freq u a k : ℂ)‖ ≤ m j) → (∀ u, ‖shift u‖ ≤ L*m j) →
    ∃ poly : Λ → MvPolynomial σ F, ∀ u, ((poly u).totalDegree:ℝ) ≤ (m j:ℝ)*R^(d+3) ∧
      (∀ a, ∃ l t : ℤ, (2 : F) ^ bits * (poly u).coeff a = (l : F) + (t : F) * im) ∧
      (∀ τ : F →+* ℂ, Real.log (1 + ∑ a ∈ (poly u).support, ‖τ ((poly u).coeff a)‖) ≤ (m j:ℝ)*R^(d+3)) ∧
      ∀ x ∈ S, ‖eval (z x) (MvPolynomial.map ρ (poly u)) -
        (∏ a, character e exp (freq u a) (y x a)) *
        Complex.exp (shift u * x (dir.symm (.inl ())))‖ ≤ (1/2:ℝ)^(M/2) := by
  intro U hU coord σ C dir y z
  obtain ⟨G,hG,hbound⟩ := mixedSourceBound bix dir e mark
  have hmax : 1 ≤ max G L := hG.trans (le_max_left _ _)
  filter_upwards [mixedSourceApprox E e exp hexp onto ker t emb i he hi q hq s hs externalFW
    δ p w hb h dim hmax] with b hb'
  intro w₀
  filter_upwards [hb' w₀] with d hd
  filter_upwards [hd] with j hj
  intro R eta M
  obtain ⟨bits,hbits,happrox⟩ := hj
  refine ⟨bits,hbits,?_⟩
  intro F _ ρ im him Λ S hS hsite hw freq shift hf hshift
  choose hy hframe using fun (x : S) a => hsite x.val x.property a
  have hcoord (x : S) (a k) : z x.val (.inr (a,k)) =
      ambientEval _ (y x.val a).toMul (hy x a)
        (totalCoords E hU δ s hs (localizedFamily δ p w) k) := by
    change sectionAt C (C.coord k) (y x.val a) = _
    rw [sectionAt, dif_pos (show (y x.val a).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U from hy x a)]
    rfl
  obtain ⟨poly,hpoly⟩ := happrox ρ im him (fun x : S => z x.val) (fun x => y x.val)
    hy hcoord hframe (fun x => hw _ x.property) freq (fun a => -shift a) hf
    (fun a => (norm_neg _).le.trans ((hshift a).trans
      (mul_le_mul_of_nonneg_right (le_max_right G L) (Nat.cast_nonneg _))))
    (fun a x => (hbound exp ker _ (Nat.cast_nonneg _) (freq a) (hf a) x.val (hS _ x.property)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left G L) (Nat.cast_nonneg _))))
  refine ⟨poly,fun a => ⟨(hpoly a).1,(hpoly a).2.1,(hpoly a).2.2.1,?_⟩⟩
  intro x hxs
  have hr := (hpoly a).2.2.2 ⟨x,hxs⟩
  simp only [additiveCorrection, map_mul, eval_C, eval_X, neg_neg] at hr
  exact hr

#print axioms mixedSourceSamples
end Q484.ChartPhysical
