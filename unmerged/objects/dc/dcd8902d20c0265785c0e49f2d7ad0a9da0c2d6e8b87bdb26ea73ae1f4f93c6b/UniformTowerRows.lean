import Q484.QuantFull.UniformRowsAt
import Q484.Scales.UniformTower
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
theorem uniformTowerRows {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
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
    
    [Fintype BIdx] [Fintype CIdx] 
    {dim l : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    {base : fieldSource K ⟶ E.total}
    (hx : pointSupport E.total base ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ)
    {power : ℕ} (hp : 2 ≤ power)
    (u : T → ℂ) (target : ℝ)
    {L : Type} [Field L] [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ]
    (k : ℕ) :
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

    ∃ d : ℕ, ∀ α : {x : ℝ // 0 ≤ x}, ∃ b : ℕ, ∀ m aux, PaperScale m aux →
      ∀ᶠ j in atTop, uniformRowsAt (L := L) E C e exp t bix ιe mark u D target k power d α b (m j) (aux j) := by
  intro hU σ C v Ψ M D hD
  apply PaperScale.uniform_pair (uniformRowsAt (L := L) E C e exp t bix ιe mark u D target k power)
  intro m aux h
  obtain ⟨Idx,inst,f,i₁,hi₁,hC⟩ := mixedSourceOpen E emb i he δ hx
  obtain ⟨b₀,hb₁⟩ := (eventualPureRows E e exp hexp onto ker t emb i he hi q hq s hs externalFW
    δ p w hb h bix ιe mark hx hp u target).exists
  obtain ⟨d,hd⟩ := hb₁.exists
  refine ⟨d,?_⟩
  intro α
  let c : ℝ := ((d+6+2+8:ℕ):ℝ)
  obtain ⟨b,hb'⟩ := (eventualSourceOrbit (L := L) C hexp t D hD bix ιe e mark u onto f i₁ hi₁ hC.le
    h hp α.property (show (0:ℝ) ≤ 2 by norm_num) d k (le_refl c)).exists
  have hpos : 0 ≤ towerCutExponent k d b := by unfold towerCutExponent; positivity
  refine ⟨b,?_⟩
  refine ((hd.and hb').and (eventualTowerSide h α.property hpos)).mono ?_
  rintro j ⟨⟨hj,ho₀⟩,hside⟩
  unfold uniformRowsAt
  intro σ' v' Ψ' M' R N P cMin ℓ
  obtain ⟨hP,hr,side⟩ := hside
  obtain ⟨hl,hR,hN,hlm,orb⟩ := ho₀
  obtain ⟨hn,pr⟩ := hj
  refine ⟨hr,hl,hR,hN,hlm,side,hn,?_⟩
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
  intro C₀ hc g
  have hcc : c ≤ C₀ := by
    refine le_trans ?_ hc
    unfold c cMin towerCutExponent
    push_cast
    linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k), (Nat.cast_nonneg b : (0:ℝ) ≤ b)]
  have hinc : (2:ℝ)^(P*R^c) ≤ (2:ℝ)^(P*R^C₀) := by
    have hp' : 0 ≤ P := zero_le_one.trans hP
    have hr' : 1 ≤ R := hr
    gcongr
    norm_num
  refine rawOrbitIncrease ιe label hinj ho Q hf g _ _ _ hinc ?_
  unfold sourceOrbitAt at orb
  exact @orb nz F fld nf alg algl st σ₀ hσ₀ label hlab Q hinj ho hf hdiv bad hbad keep poly
    (jetOrder (m j)) (paper_order_le (m j) k) (fun u => (hpoly u).1)
    (fun u => (hpoly u).2.2.1) g freq

#print axioms uniformTowerRows
end Q484.QuantTheta
