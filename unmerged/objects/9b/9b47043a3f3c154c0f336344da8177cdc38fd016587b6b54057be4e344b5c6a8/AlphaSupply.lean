import Q484.QuantFull.AlphaStationOfLayer
import Q484.QuantFull.AlphaReady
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
theorem alphaSupply {K Ω L I : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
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
    (count : powerTorsionSource K Ω) (hggk : GGKComparison (K:=K) A)
    (hsil : SilvermanHeight (K:=K) A)
    (hc : E.goodParameters params)
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E)
    (hiU : f ⁻¹ᵁ U K i ≠ ⊥)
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
  intro σ v₀ hm hover expE u₀ Ψ U
  letI := (sectionConstants C).toAlgebra
  obtain ⟨D₁,S,hS,_,d,c,ready⟩ := alphaReady (Ω:=Ω) (p:=p) E hM f fw i hn g hg hdim hdg
    R e expc t mark u onto ker ep v ww hs ctrl bix ιe zero add hd hd1 hv hw mem recv
    bound he hU count hggk hsil hc bost hiU hexp Z X present chars hx hC ht haff gen k hk 49
  let w := max (max 41 (d+3) + max 41 (d+3) + 1) (64*(g+5)+1)
  let cost := towerLargeExponent d w + 131
  let b := max (6*(d+w+50)+131) cost
  let z := (b:ℝ)+5+10*((2*(k+65):ℕ):ℝ)
  have hb : 43 ≤ (b:ℝ) := by exact_mod_cast (show 43 ≤ b by unfold b; omega)
  have hcost : 46 ≤ (cost:ℝ) := by exact_mod_cast (show 46 ≤ cost by unfold cost; omega)
  have hbc : (cost:ℝ) ≤ b := by exact_mod_cast (show cost ≤ b from le_max_right _ _)
  have hnk : 0 ≤ ((2*(k+65):ℕ):ℝ) := Nat.cast_nonneg _
  refine ⟨z,cost,2,by unfold z; linarith,by unfold z; linarith,hcost,by unfold z; linarith,?_⟩
  intro θ hθ hθ' M D scale accuracy hacc
  let E₀ := 2*(2*(z+1)+1)
  let Cmin := fun bs => max 0 (towerCutExponent k d bs + 41)
  obtain ⟨bs,br,layers⟩ := ready c w b cost le_rfl (le_max_left _ _) (le_max_right _ _)
    (le_max_left _ _) (le_max_right _ _) (by unfold cost; omega) 2 le_rfl θ hθ hθ' M D scale
    accuracy hacc E₀ Cmin
  let C₀ := max (Cmin bs) (receiveExponent d k br (nodeAccuracy E₀ accuracy) + 45)
  refine ⟨E₀,nodeK l c c 1,C₀,b,(b:ℝ)+2,le_rfl,le_trans (le_max_left _ _) (le_max_left _ _),
    hb,by unfold z; linarith,le_rfl,?_⟩
  have hw' : 1 ≤ w := by unfold w; omega
  have hcos : ((towerLargeExponent d w+130:ℕ):ℝ) ≤ (cost:ℝ)-1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show towerLargeExponent d w+130+1 ≤ cost by unfold cost; omega)
  filter_upwards [layers,alphaStationOfLayer (L:=Ω) (p:=p) E C e expc t bix ιe mark u D₁ S hS
    R k d w c hw' σ (Sum.elim v ww) mem ball θ 49 2 hθ le_rfl scale] with j hj station
  exact station bs C₀ cost E₀ b ((b:ℝ)+2) accuracy
    (le_trans (le_max_right _ _) (le_max_left _ _)) hcos hj.1 hj.2

#print axioms alphaSupply
end Q484.OneEquation
