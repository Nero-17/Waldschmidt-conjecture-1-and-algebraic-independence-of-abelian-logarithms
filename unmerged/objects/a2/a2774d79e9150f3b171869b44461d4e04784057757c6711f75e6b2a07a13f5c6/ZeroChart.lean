import Q484.ChartPhysical.MixedSourceGrid
import Q484.ChartPhysical.MixedSourceKeep
import Q484.ChartPhysical.MixedSourcePresentation
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.ChartPhysical Q484.Division Q484.Local
open Q484.ChartFull
open Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 7000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open Q484.ReceivingFull Q484.Main Q484.Mixed
open Q484.CompareFull Q484.QuantTheta
open Q484.Tubes Q484.FourierCut
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)
theorem zeroChart {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (Z : E.total.left.Opens) {ρ : Type} [Fintype ρ] (X : ρ → Γ(E.total.left,Z))
    (present : SourcePresentation E Z X)
    (fw : ∀ {r : ℕ} (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb]
      (i : Fin r) (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i)), characterSection84 E emb i q)
    {dim l : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    {base : fieldSource K ⟶ E.total}
    (hx : pointSupport E.total base ∈ Z)
    {power : ℕ} (hp : 2 ≤ power)
    {L : Type} [Field L] [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ]
    {m aux : ℕ → ℕ} (h : PaperScale m aux) :
    let C := receivingRegular E Z X hx
    ∀ᶠ j in atTop,
    let N := m j ^ power
    0 < N ∧ ∀ [NeZero N],
    ∃ chart : Finset (FullGrid (Fin n ⊕ T) N),
      chart.card * ⌊smoothR (m j)⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n ⊕ T) N) ∧
    ∀ {F : Type} [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L]
      (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
      (hlab : ∀ a, vectorEmbedding E T (towerPoints K L ℂ E.total)
        (algebraMap L ℂ) (vectorTower E T F L (label a)) =
        periodValue (complexProductExp (exp.comp e.toLinearMap.toAddMonoidHom)) N a)
      (hinj : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ a, label a = y),
      ∀ y ∉ chart, mixedKeep C (fun a : Option (Fin dim) => (gridBlock 0 label y (a.map bix)).1) := by
  cases present with
  | @chart r emb closed i he hi q hq s hs a b δ p w hb =>
    intro C
    obtain ⟨_,_,hd⟩ := (mixedSourceGrid E e exp hexp onto ker t emb i he hi q hq s hs
      (fw emb i q) δ p w hb h bix ιe 0 hx hp 0 0).exists
    obtain ⟨_,hj⟩ := hd.exists
    filter_upwards [hj] with j hgrid
    intro N
    obtain ⟨hN,_,_,_,hrows⟩ := hgrid
    refine ⟨hN,?_⟩
    intro instN
    obtain ⟨_,bad,_,_,hcard,_,_,_,_,hcenter,_⟩ := @hrows instN
    refine ⟨bad,hcard,?_⟩
    intro F fld alg algL st label hlab hinj ho y hy
    letI := vectorAction E T F
    let σL := IsScalarTower.toAlgHom K L ℂ
    let τ := σL.comp (IsScalarTower.toAlgHom K F L)
    have hf : ∀ g : F ≃ₐ[K] F, vectorAct E T g (N • (0 : vectorPoints E T F)) = N • 0 := by
      intro g
      rw [smul_zero, map_zero]
    have hQ : restrictPoints E.total (embeddingArrow σL)
        (vectorTower E T F L 0).1 = exp ((N:ℂ)⁻¹ • 0) := by
      rw [map_zero, smul_zero, map_zero]
      exact map_zero _
    refine mixedSourceKeep C bix ιe exp e σL label hlab 0 0 hQ hinj ho hf 1 τ (fun _ => rfl) y ?_
    rw [map_one]
    exact hcenter y hy

#print axioms zeroChart
end Q484.QuantTheta
