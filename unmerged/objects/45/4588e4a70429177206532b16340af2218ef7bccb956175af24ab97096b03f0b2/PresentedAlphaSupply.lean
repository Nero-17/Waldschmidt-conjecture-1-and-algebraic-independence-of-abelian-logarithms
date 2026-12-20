import Q484.QuantFull.AlphaSupply
import Q484.MixedFull.PresentedGeometry
import Q484.QuantFull.EventualLayerArithmetic
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.OneEquation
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

open Q484.MovingCompare Q484.Stopping NumberField IsDedekindDomain
open scoped NumberField
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

open Q484.General
open scoped Fin.CommRing
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 20000000

open Q484.Signed Q484.Criterion Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Corners Q484.Compression
open Q484.AddChange Topology
set_option maxHeartbeats 60000000
set_option maxRecDepth 30000
open NormedSpace Q484.AddSection Q484.AddGraph
theorem presentedAlphaSupply {K Ω L I : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [IsScalarTower ℚ K L] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) (refs : MixedArithmeticReferences)
    [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] [Algebra Ω L] [IsScalarTower K Ω L] [IsUltrametricDist L]
    [Fintype I] (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    [IsAlgClosed L] [CompleteSpace L] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (torsion : ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F], powerTorsionSource K F)
    (height : SymmetricHeight (K:=K) A)
    (hclass : Q484.Rank.BostDimension (baseChangeAbelian Ω A))
    (hgu : (baseChangeExtension Ω E).universal)
    (i : I) (hn : Nonempty (f ⁻¹ᵁ U K i)) {n : ℕ} (hnpos : 0 < n) {T : Type} [Fintype T] [DecidableEq T]
    (R : E.points × Additive (T → Kˣ))
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (expc : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) (u : T → ℂ)
    (onto : Function.Surjective expc)
    (ker : ∀ z, (expc.comp e.toLinearMap.toAddMonoidHom) z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (ep : (Fin n → L) → E.ambientPoints L) (v : Fin n → L) (ww : T → L)
    (hs : ∀ n : ℕ, ¬ p ∣ n → ∃ z : vectorPoints E T L,
      n • z = vectorMarked E T R ∧ ∀ j : ℕ,
      (j • z).1 = ep (((j : L) / (n : L)) • v) ∧
      ∀ i, ((j • z).2.toMul i : L) = exp (((j : L) / (n : L)) * ww i))
    {ρ : Type} [Fintype ρ] {dim l : ℕ}
    {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {C : RegularChart E.total base ρ} {B δ : ℝ}
    (ctrl : jetControl E params good ep C B δ)
    (bix : Fin dim ≃ Fin n ⊕ T)
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))

    (zero : ep 0 = 0)
    (add : ∀ s t : Fin n → L, ‖s‖ ≤ δ → ‖t‖ ≤ δ → ep (s + t) = ep s + ep t)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hv : ∀ u, ‖Sum.elim v ww u‖ ≤ δ/2)
    (hw : ∀ i, ‖ww i‖ ≤ (p:ℝ)⁻¹/2)
    (mem : ∀ i, Sum.elim v ww i ∈ closure (Set.range (IsScalarTower.toAlgHom ℚ K L)))
    {Cbad : ℕ} (recv : MarkedReceivers (Ω := Ω) E p R ep v ww good C B δ Cbad mem)
    (bound : ∀ (N : ℕ) [NeZero N], ¬ p ∣ N → ∀ Y : E.ambientPoints L, N • Y = 0 →
        inChart ((projectAmbient E L Y).toMul.left ≫ f) i →
        ∀ t : L, ‖t‖ ≤ 1 → rowBound E C.U C.coord B (Y + ep (t • v)))
    (he : f ≫ projection I K = A.variety.hom)
    (hU : C.U = E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i))
    (hgc : (baseChangeExtension Ω E).goodParameters (changeChart Ω params))
    (periods : ∀ [Algebra K ℂ], bostPeriods E)
    (hexp : complexExponential E expc)
    (Z : E.total.left.Opens) (X : ρ → Γ(E.total.left,Z))
    (present : SourcePresentation E Z X)
    (chars : ∀ {r : ℕ} (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb]
      (i : Fin r) (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i)), characterSection84 E emb i q)
    (hx : pointSupport E.total base ∈ Z) (hC : C = receivingRegular E Z X hx)
    (ht : ∀ a, t a = chartDerivative (baseChart ℂ params) a)
    (haff : IsAffineOpen Z) (gen : Function.Surjective (MvPolynomial.aeval (R := K) X))
    (k : ℕ) (hk : 2 ≤ k)
    [IsGalois K Ω] [AlgebraicGeometry.IsIntegral A.variety.left] [Nonempty (Fin n ⊕ T)]
    (ball : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F) :
    let σ := IsScalarTower.toAlgHom ℚ K L
    let v₀ := markedPlace σ.toRingHom
    ∀ [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})],
    let expE := expc.comp e.toLinearMap.toAddMonoidHom
    let u₀ := Sum.elim (e.symm mark) (complexTorusFrame.symm u)
    let Ψ := LinearMap.toMatrix' (e.trans t).symm.toLinearMap
    let U := ω • period (T := T) Ψ ω⁻¹
    ∃ z cost C₂ : ℝ, 41 ≤ z ∧ 10*((2*(k+65):ℕ):ℝ) ≤ z ∧ 46 ≤ cost ∧ cost+3 ≤ z ∧
      ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ M D, PaperScale M D → ∀ accuracy : ℝ, 0 < accuracy →
      ∃ E₀ K₀ C₀ b cGrid : ℝ, 2*(2*(z+1)+1) ≤ E₀ ∧ 0 ≤ C₀ ∧ 43 ≤ b ∧ b+5 ≤ z ∧ b+2 ≤ cGrid ∧
        ∀ᶠ j in atTop, AlphaStation (L:=Ω) (p:=p) E T (Fin n) R expE u₀ (Sum.elim (t mark) u)
          ιe ω U σ (Sum.elim v ww) mem k θ E₀ cost 49 C₂ K₀ C₀ b cGrid accuracy (M j) (D j) := by
  intro σ v₀ hmax hover
  letI : Nonempty (Fin n) := ⟨⟨0,hnpos⟩⟩
  obtain ⟨dimEq,pos⟩ := Q484.Division.parameter_dimension_pos Ω E hclass hgu params good hgc
  have hiU : f ⁻¹ᵁ U K i ≠ ⊥ := by
    obtain ⟨x,hx⟩ := hn
    intro h
    rw [h] at hx
    exact hx
  exact alphaSupply (Ω:=Ω) (p:=p) E (refs.finiteFlat A) f
    (geometricCounts (closedTorsion_of_power (torsion L))) i hn _ pos rfl dimEq R e expc t mark u
    (onto.comp e.surjective) ker ep v ww hs ctrl bix ιe zero add hd hd1 hv hw
    mem recv bound he hU (torsion Ω) height.ggk height.silverman good (fun σ => @periods σ.toAlgebra) hiU
    hexp Z X present chars hx hC ht haff gen k hk ball

#print axioms presentedAlphaSupply
end Q484.OneEquation
