import Q484.QuantFull.EventualPureRows
import Q484.QuantFull.EventualSourceOrbit
import Q484.ChartPhysical.PaperRankScale
import Q484.ChartPhysical.MixedSourceOpen
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.ChartPhysical Q484.Division Q484.Local
open Q484.ChartFull
open Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true

open Q484.ReceivingFull Q484.Main Q484.Mixed
open Q484.CompareFull Q484.QuantTheta
open Q484.Tubes Q484.FourierCut
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)
theorem commonTowerRows {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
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
    (u : T → ℂ) (target : ℝ)
    {L : Type} [Field L] [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ]
    {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    let hU := (affine_U K i).preimage emb
    let σ := Unit ⊕ (Option (Fin dim) × ((BIdx ⊕ CIdx ⊕ Unit) ⊕ Fin E.degree))
    let C := receivingRegular E _ (totalCoords E hU δ s hs (localizedFamily δ p w)) hx
    let v := Sum.elim (t mark) u
    let Ψ := LinearMap.toMatrix' (e.trans t).symm.toLinearMap
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix v).submatrix ιe ιe)ᵀ
    ∀ (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
        (hD : ∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
          ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
            sectionValue C.U (D i s) y.toMul.left hy),
    ∀ᶠ b : ℕ in atTop, ∀ᶠ d : ℕ in atTop,
    ∀ C₀ : ℝ, ((d+6+2+8:ℕ):ℝ) ≤ C₀ → ∀ᶠ b' : ℕ in atTop, ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let N := m j ^ power
    let P := precision α (m j) (aux j)
    let s₀ := ((d+6+2+6:ℕ):ℝ) + 1
    let ℓ := ⌈P * R ^ (s₀ + (2:ℝ) + (k:ℝ) + 70 + ((b':ℝ)+1) + 1)⌉₊
    0 < ℓ ∧ 0 < ⌊R⌋₊ ∧ ℓ * ⌊R⌋₊ ^ 40 ≤ N ∧ ℓ ≤ (m j)^2 ∧
    0 < N ∧ ∀ [NeZero N],
    ∃ (bits : ℕ) (bad : Finset (FullGrid (Fin n ⊕ T) N)),
      (bits:ℝ) ≤ (m j:ℝ)*R^(d+3) ∧
      bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n ⊕ T) N) ∧
    ∀ {F : Type}
      [Field F] [NumberField F] [Algebra K F] [Algebra F L] [IsScalarTower K F L]
      (σ₀ : F →ₐ[ℚ] ℂ) (hσ₀ : ∀ x, σ₀ x = algebraMap L ℂ (algebraMap F L x))
      (im : F) (him : σ₀ im = Complex.I)
      (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
      (hlab : ∀ a, vectorEmbedding E T (towerPoints K L ℂ E.total)
        (algebraMap L ℂ) (vectorTower E T F L (label a)) =
        periodValue (complexProductExp (exp.comp e.toLinearMap.toAddMonoidHom)) N a)
      (Q : vectorPoints E T F)
      (hinj : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ a, label a = y)
      (hf : ∀ g : F ≃ₐ[K] F, vectorAct E T g (N • Q) = N • Q)
      (hdiv : vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
        (vectorTower E T F L Q) = complexProductExp (exp.comp e.toLinearMap.toAddMonoidHom)
          ((N : ℂ)⁻¹ • Sum.elim (e.symm mark) (complexTorusFrame.symm u))),
    (∀ y ∉ bad, mixedKeep C (fun a : Option (Fin dim) => (gridBlock Q label y (a.map bix)).1)) ∧
    ∃ poly : BoundedFrequency l (m j) → MvPolynomial σ F, ∀ freq,
      ((poly freq).totalDegree:ℝ) ≤ (m j:ℝ)*R^(d+3) ∧
      (∀ a, ∃ l t : ℤ, (2 : F) ^ bits * (poly freq).coeff a = (l : F) + (t : F) * im) ∧
      (∀ τ : F →+* ℂ, Real.log (1 + ∑ a ∈ (poly freq).support, ‖τ ((poly freq).coeff a)‖) ≤ (m j:ℝ)*R^(d+3)) ∧
      
      let b₁ := fun y : FullGrid (Fin n ⊕ T) N => letterCoeff (poly freq) (mixedCoordinates bix (mixedDirectionIndex bix ιe)
        C D ((y.1.val : F) / N) (fun a => (gridBlock Q label y (a.map bix)).1))
      let extra := fun y => torusJet (pureColumnValue bix label y) (pureColumnFreq bix ιe freq)
        (fun i => (pureColumnWeight bix ιe freq i : F))
      let tor := fun y => torusJet (gridTorus label Q y) (sourceTorusFreq ιe freq)
        (fun i => (gridWeight ιe (sourceTorusFreq ιe freq) i : F))
      let rows := fun y => Q484.Mixed.jetConvolution (Q484.Mixed.jetConvolution (b₁ y) (extra y)) (tor y)
      (∀ y ∉ bad, ∀ k : Fin l → ℕ, (∑ i, k i) < jetOrder (m j) →
        ‖σ₀ (rows y k) -
          mixedMode ιe M freq y k‖ ≤ (2:ℝ)^(-((m j:ℝ)*R^target))) ∧
      letI := vectorAction E T F
      ∀ g : F ≃ₐ[K] F, RawOrbit ιe label hinj ho Q hf (jetOrder (m j)) (m j) ℓ ⌊R⌋₊ g
        (Q484.Quant.orbitEmbedding σ₀ g).toRingHom M rows ((2:ℝ)^(-(P*R^(2:ℝ)))) ((2:ℝ)^(P*R^C₀)) := by
  intro hU σ C v Ψ M D hD
  obtain ⟨Idx,inst,f,i₁,hi₁,hC⟩ := mixedSourceOpen E emb i he δ hx
  refine (eventualPureRows E e exp hexp onto ker t emb i he hi q hq s hs externalFW
    δ p w hb h bix ιe mark hx hp u target).mono ?_
  intro b hb₁
  refine hb₁.mono ?_
  intro d hd C₀ hC₀
  refine (eventualSourceOrbit (L := L) C hexp t D hD bix ιe e mark u onto f i₁ hi₁ hC.le
    h hp hα (show (0:ℝ) ≤ 2 by norm_num) d k hC₀).mono ?_
  intro b' hb'
  refine (hd.and hb').mono ?_
  rintro j ⟨hj,ho₀⟩
  intro R N P s₀ ℓ
  obtain ⟨hl,hR,hN,hlm,orb⟩ := ho₀
  obtain ⟨hn,pr⟩ := hj
  refine ⟨hl,hR,hN,hlm,hn,?_⟩
  intro nz
  obtain ⟨bits,bad,hbits,hbad,rows⟩ := @pr nz
  refine ⟨bits,bad,hbits,hbad,?_⟩
  intro F fld nf alg algl st σ₀ hσ₀ im him label hlab Q hinj ho hf hdiv
  obtain ⟨keep,poly,hpoly⟩ := rows σ₀ hσ₀ im him label hlab Q hinj ho hf hdiv
  refine ⟨keep,poly,?_⟩
  intro freq
  obtain ⟨ha,hb₂,hc,he₁⟩ := hpoly freq
  refine ⟨ha,hb₂,hc,he₁ D hD,?_⟩
  letI := vectorAction E T F
  intro g
  unfold sourceOrbitAt at orb
  exact @orb nz F fld nf alg algl st σ₀ hσ₀ label hlab Q hinj ho hf hdiv bad hbad keep poly
    (jetOrder (m j)) (paper_order_le (m j) k) (fun u => (hpoly u).1)
    (fun u => (hpoly u).2.2.1) g freq

#print axioms commonTowerRows
end Q484.QuantTheta
