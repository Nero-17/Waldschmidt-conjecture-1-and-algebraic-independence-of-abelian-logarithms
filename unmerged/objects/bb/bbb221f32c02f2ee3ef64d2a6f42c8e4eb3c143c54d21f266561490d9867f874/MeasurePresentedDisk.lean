import Q484.ChartPhysical.MixedPresentedDisk
import Q484.QuantFull.MeasureRows
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical TensorProduct
namespace Q484.ReceivingFull
open Q484.Quant Q484.Division Q484.Upper Q484.Scales Q484.Stopping Q484.Criterion
open Q484.AddGauss Q484.Readout Q484.Geometry Q484.Local Q484.Main Q484.Mixed
open Q484.Projection.ProjectiveChart Q484.TangentBase Q484.Arch Q484.Spread
open Q484.Projection Q484.AddChange Q484.Division Q484.OneEquation NormedSpace
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem measurePresentedWitness {K L T : Type} [Field K] [NumberField K]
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
    [Nonempty (Fin d)] [Nonempty (Fin d ⊕ T)]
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
    (hexp : complexExponential E cexp) :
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
    ∀ W ∈ 𝓝 (0 : Fin d → L), ∀ V ∈ 𝓝 (0 : L),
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
      ∃ c₀ : ℕ, 0 < c₀ ∧ SchemeRemond E T M c₀ Ω := by
  letI : IsUltrametricDist L := (local_norm p L).1
  obtain ⟨m,f,closed,hf,hne,Z,ρ,ft,X,inc,haff,hgen,pres,H,δ,hH,hδ,hle,add,rebase,W₀,hW₀,V₀,hV₀,small⟩ :=
    mixed_presented_disk p L E C good chart expA he h0 ha hder han projective R hR cor dense hexp
  refine ⟨m,f,closed,hf,hne,Z,ρ,ft,X,inc,haff,hgen,pres,H,δ,hH,hδ,hle,add,?_⟩
  intro W hW V hV
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hball : Metric.ball (0 : L) ((p:ℝ)⁻¹/2) ∈ 𝓝 (0 : L) :=
    Metric.ball_mem_nhds _ (by positivity)
  obtain ⟨e,k,he',hk,v,M,hM,hden,hb,hi',hm,hw',hu',divs,hindM,hfail,hind',witness⟩ :=
    rows (W ∩ W₀) (inter_mem hW hW₀) ((V ∩ V₀) ∩ Metric.ball 0 ((p:ℝ)⁻¹/2)) (inter_mem (inter_mem hV hV₀) hball)
  obtain ⟨j,hx,ctrl⟩ := rebase M.1 hden
  obtain ⟨hsmall,bound⟩ := small (l M.1) (fun i => (logp (M.2.toMul i)).toAdd)
    (fun t ht => (hw' t ht).2) (fun i => (hu' i).1.2)
  have hw (i : T) : ‖(logp (M.2.toMul i)).toAdd‖ ≤ (p:ℝ)⁻¹/2 := by
    exact le_of_lt (by simpa only [Metric.mem_ball,dist_zero_right] using (hu' i).2)
  exact ⟨e,k,he',hk,v,M,hM,hden,hb,hi',hm,fun t ht => (hw' t ht).1,fun i => (hu' i).1.1,
    divs,hindM,hfail,hind',j,hx,ctrl,hsmall,hw,bound,witness⟩

#print axioms measurePresentedWitness
end Q484.ReceivingFull


