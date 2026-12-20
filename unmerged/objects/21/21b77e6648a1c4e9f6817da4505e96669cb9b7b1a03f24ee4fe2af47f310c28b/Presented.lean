import Q484.ZeroReceive.Disk
import Q484.ZeroReceive.Receivers
import Q484.ReceivingFull.MixedChartReceivers
import Q484.QuantFull.MeasurePresentedDisk
open Q484.Signed Q484.OneEquation NumberField IsDedekindDomain
open Q484.QuantTheta
open NormedSpace
open Q484.Projection.ProjectiveChart
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.Quant Q484.Division Q484.Upper Q484.Scales Q484.Stopping Q484.Criterion
open Q484.ReceivingFull Q484.ChartPhysical Q484.Stopping Q484.FourierCut
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase
open Q484.Local Q484.Smooth MvPolynomial
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false


open Q484.Mixed Q484.General

open Q484.Projection Q484.AddChange Filter Topology
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology

theorem measurePresentedReceiversAll {K L T : Type} [Field K] [NumberField K]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [Fintype T]
    {A : AbelianVariety K} (E : VectorExtension A)
    {Ω : Type} [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    (R : E.points) {p : ℕ} [hp : Fact p.Prime] [CompleteSpace L] [IsAlgClosed L]
    [NormedAlgebra ℚ_[p] L] [IsScalarTower ℚ ℚ_[p] L]
    {d : ℕ} (C : E.parameters (Fin d))
    (l : E.points →+ (Fin d → L)) (hn : E.normalizedLog p C l)
    (expA : (Fin d → L) → E.ambientPoints L)
    (u : Kˣ) (a : T → Kˣ) (logp : Kˣ →* Multiplicative L)
    (hl : NormalizedLog p (algebraMap K L) logp)
    [Nonempty (Fin d ⊕ T)]
    {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (ex : Y →+ fieldRows E.total ℂ) (basis : Module.Basis (Fin d) ℤ ex.ker)
    (co : Y ≃ₗ[ℂ] (Fin d → ℂ))
    {r₀ : ℕ} {D₀ : ℝ} (rows : measureRows (Ω := Ω) (p := p) E R C l hn expA u a logp hl r₀ D₀)
    (good : E.goodParameters C) (chart : chartGood C)
    (he : ContinuousAt expA 0) (h0 : expA 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin d → L) × (Fin d → L)), expA (z.1 + z.2) = expA z.1 + expA z.2)
    (hder : HasFDerivAt (E.ambientCoord C ∘ expA) (ContinuousLinearMap.id L (Fin d → L)) 0)
    (han : AnalyticAt L (E.ambientCoord C ∘ expA) 0)
    (projective : ProjectiveEmbedding A)
    (hR : DenseRange (fun m : ℤ => pointSupport A.variety
      (m • E.project (fieldSource K) R).toMul))
    (cor : corpetModel) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {cexp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E cexp)
    [Algebra Ω L] [IsScalarTower K Ω L] [IsScalarTower ℚ K L]
    (finite : A.MilneFiniteFlat) (fw : geometricIntersectionInput K L)
    (g : ℕ) (hdim : Module.finrank K (lieSpace A.variety A.origin) = g)
    (hdg : d = 2*g) :
    letI : IsUltrametricDist L := (local_norm p L).1
    ∃ (m : ℕ) (f : A.variety.left ⟶ space (Veronese.Coord (Fin m)) K),
      IsClosedImmersion f ∧ f ≫ projection (Veronese.Coord (Fin m)) K = A.variety.hom ∧
      Nonempty (f ⁻¹ᵁ U K none) ∧
    ∃ (Z : E.total.left.Opens) (ρ : Type) (_ : Fintype ρ) (X : ρ → Γ(E.total.left,Z)),
      E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K none) = Z ∧
      IsAffineOpen Z ∧ Function.Surjective (MvPolynomial.aeval (R := K) X) ∧
    Q484.ChartPhysical.SourcePresentation E Z X ∧
    ∃ H δ : ℝ, 0 < H ∧ 0 < δ ∧ δ ≤ 1 ∧
      (∀ x y : Fin d → L, ‖x‖ ≤ δ → ‖y‖ ≤ δ → expA (x + y) = expA x + expA y) ∧
    ∃ Cbad : ℕ, ∀ W ∈ 𝓝 (0 : Fin d → L), ∀ V ∈ 𝓝 (0 : L),
    ∃ e k : ℕ, 0 < e ∧ 0 < k ∧ ∃ v : T → ℤ,
    ∃ M : E.points × Additive (T → Kˣ),
      M.1 = (e * k) • R ∧
      DenseRange (fun n : ℤ => pointSupport A.variety
        (n • E.project (fieldSource K) M.1).toMul) ∧
      (∀ i, u ^ v i ∈ Subgroup.zpowers u) ∧
      (∀ m : T → ℤ, (∏ i, (a i ^ e) ^ m i) ∈ (⊥ : Subgroup Kˣ) ⊔ Subgroup.zpowers u → m = 0) ∧
      M.2.toMul = (fun i => (a i ^ e / u ^ v i) ^ k) ∧
      (∀ t : L, ‖t‖ ≤ 1 → t • l M.1 ∈ W) ∧
      (∀ i, (logp (M.2.toMul i)).toAdd ∈ V) ∧
      (∀ N : ℕ, ¬ p ∣ N → ∃ z : vectorPoints E T L,
        N • z = vectorMarked E T M ∧ ∀ j : ℕ,
        (j • z).1 = expA (((j : L) / (N : L)) • l M.1) ∧
        ∀ i, ((j • z).2.toMul i : L) =
          exp (((j : L) / (N : L)) * (logp (M.2.toMul i)).toAdd)) ∧
      AlgebraicIndependent ℚ (Sum.elim (l M.1) (fun i => (logp (M.2.toMul i)).toAdd)) ∧
      (¬ IntegralMeasure (Sum.elim (l M.1) (fun i => (logp (M.2.toMul i)).toAdd)) r₀ D₀) ∧
      (∀ z : T → ℤ, (∏ i, (M.2.toMul i : K) ^ z i) = 1 → z = 0) ∧
      ∃ (j : ℤ) (hx : pointSupport E.total (j • M.1).toMul ∈ Z),
      jetControl E C chart expA (receivingRegular E Z X hx) H δ ∧
      (∀ i, ‖Sum.elim (l M.1) (fun i => (logp (M.2.toMul i)).toAdd) i‖ ≤ δ/2) ∧
      (∀ i, ‖(logp (M.2.toMul i)).toAdd‖ ≤ (p:ℝ)⁻¹/2) ∧
      (∀ (N : ℕ) [NeZero N], ¬ p ∣ N → ∀ Y : E.ambientPoints L, N • Y = 0 →
        inChart ((projectAmbient E L Y).toMul.left ≫ f) none →
        ∀ t : L, ‖t‖ ≤ 1 → rowBound E Z X H (Y + expA (t • l M.1))) ∧
      MarkedReceivers (Ω := Ω) E p M expA (l M.1) (fun i => (logp (M.2.toMul i)).toAdd)
        chart (receivingRegular E Z X hx) H δ Cbad (mixed_closure_base E C l hn logp hl M) ∧
      ∃ c₀ : ℕ, 0 < c₀ ∧ SchemeRemond E T M c₀ Ω := by
  letI : IsUltrametricDist L := (local_norm p L).1
  obtain ⟨m,f,closed,hf,hne,Z,ρ,ft,X,inc,haff,hgen,presentation,H,δ,hH,hδ,hle,add,select⟩ :=
    measurePresentedWitnessAll (Ω:=Ω) (p:=p) E R C l hn expA u a logp hl ex basis co rows good
      chart he h0 ha hder han projective hR cor dense hexp
  obtain ⟨Cbad,grid⟩ :=
    mixed_receiversAll (Ω:=Ω) (p:=p) E finite f fw none hne g hdim R hR
  refine ⟨m,f,closed,hf,hne,Z,ρ,ft,X,inc,haff,hgen,presentation,H,δ,hH,hδ,hle,add,Cbad,?_⟩
  intro W hW V hV
  obtain ⟨e,k,he',hk,v,M,hM,hden,hb,hi',hm,hw',hu',divs,hindM,hfail,hind',j,hx,ctrl,hsmall,hw,bound,witness⟩ :=
    select W hW V hV
  refine ⟨e,k,he',hk,v,M,hM,hden,hb,hi',hm,hw',hu',divs,hindM,hfail,hind',j,hx,ctrl,hsmall,hw,bound,?_,witness⟩
  unfold MarkedReceivers
  intro place N ne hpN F expE onto ker Q hQ label hlab inj sur dim l₀ D hD τ e₀ index
  intro nf fin maxpl hOver incl iso baseEq
  exact grid hdg hpN M F expE onto ker Q hQ label hlab inj sur expA (l M.1)
    (fun i => (logp (M.2.toMul i)).toAdd) divs ctrl hD τ e₀ index h0 add hδ hle
    hsmall (bound N hpN) hw place (fun _ ha => ha) (mixed_closure_base E C l hn logp hl M)
    incl iso baseEq

#print axioms measurePresentedReceiversAll
end Q484.ReceivingFull



