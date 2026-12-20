import Q484.HeightFull.ChosenPricedLayer
import Q484.QuantFull.EventualLayerArithmeticAlpha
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
theorem chosenEventualPrice {K Ω L I : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [IsScalarTower ℚ K L] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) (hM : A.MilneFiniteFlat)
    [IsAlgClosed Ω] [Algebra Ω L] [IsScalarTower K Ω L] [IsUltrametricDist L]
    [Fintype I] (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    [IsAlgClosed L] [CompleteSpace L] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (fw : geometricIntersectionInput K L)
    (i : I) (hn : Nonempty (f ⁻¹ᵁ U K i)) (g : ℕ) (hg : 0 < g)
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = g)
    {n : ℕ} (hdg : n = 2*g) {T : Type} [Fintype T] [DecidableEq T]
    (R : E.points × Additive (T → Kˣ))
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (expc : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) (u : T → ℂ)
    (onto : Function.Surjective (expc.comp e.toLinearMap.toAddMonoidHom))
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
    (D₁ : letI := (sectionConstants C).toAlgebra
      Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
    (S : Fin n → ρ → MvPolynomial ρ K)
    (hS : letI := (sectionConstants C).toAlgebra
      ∀ a j, aeval C.coord (S a j) = D₁ a (C.coord j))
    (ctrl : jetControl E params good ep C B δ)
    (hD : SectionDirectionsL (E := E) C params good (fun i => ⇑(D₁ i)))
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
    (count : powerTorsionSource K Ω) (hggk : GGKComparison (K:=K) A)
    (hsil : SilvermanHeight (K:=K) A)
    (hc : E.goodParameters params)
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E)
    (hiU : f ⁻¹ᵁ U K i ≠ ⊥) :
    let v₀ := markedPlace (IsScalarTower.toAlgHom ℚ K L).toRingHom
    ∀ [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})],
    ∃ c₀ : ℕ, ∀ {m D' : ℕ → ℕ} (_ : PaperScale m D') (k : ℕ) (_ : 2 ≤ k) (d c w : ℕ) (_ : c₀ ≤ c)
    (_ : max 41 (d+3) + max 41 (d+3) + 1 ≤ w) (_ : 64*(g+5)+1 ≤ w)
    (cost b₀ : ℕ) (_ : towerLargeExponent d w + 130 ≤ cost)
    (_ : max (towerLargeExponent d w + 131) (6*(d+w+50)+131) ≤ b₀)
    (α : {x : ℝ // 0 ≤ x}) (_ : 0 < α.val),
    ∀ᶠ j in atTop, ChosenPricedLayer (L := Ω) (p := p) E C e expc t bix ιe mark u D₁ R k d c w
      (IsScalarTower.toAlgHom ℚ K L) (Sum.elim v ww) mem α.val cost b₀ c (m j) (D' j) := by
  intro v₀ _ _
  obtain ⟨c₀,ready⟩ := eventualLayerArithmeticAlpha (Ω:=Ω) (p:=p) E hM f fw i hn g hg hdim hdg
    R e expc t mark u onto ker ep v ww hs D₁ S hS ctrl hD bix ιe zero add hd hd1 hv hw
    mem recv bound he hU count hggk hsil hc bost hiU
  refine ⟨c₀,?_⟩
  intro m D' paper k hk d c w hcc hw₀ hw₁ cost b₀ hcost hb α hα
  have hn' : 0 < n := by omega
  letI : Nonempty (Fin n ⊕ T) := ⟨Sum.inl ⟨0,hn'⟩⟩
  have ar := ready paper k hk d c w hcc hw₀ hw₁ b₀ (le_of_max_le_right hb) α.val α.property
  have price := chosenPricedLayerOfArithmetic (L:=Ω) (p:=p) E C e expc t bix ιe mark u D₁
    R k d c w v ww mem recv hD S hS onto ker hk (by omega) hd hd1 α hα c cost b₀ hcost
    (le_of_max_le_left hb) paper
  filter_upwards [ar,price] with j ha hp
  exact hp ha

#print axioms chosenEventualPrice
end Q484.OneEquation
