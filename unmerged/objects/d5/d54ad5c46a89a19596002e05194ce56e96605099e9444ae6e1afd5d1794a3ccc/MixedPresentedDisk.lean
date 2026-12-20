import Q484.ChartPhysical.MixedSourcePresentation
import Q484.ReceivingFull.MixedDisk
import Q484.Main.CommonChart
import Q484.Main.ArithmeticJetDisk
open Q484.Projection Q484.AddChange Q484.Division
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.AddGauss Q484.Readout Q484.Geometry Q484.Local Q484.Main
open Q484.Projection.ProjectiveChart Q484.TangentBase Q484.Arch Q484.Spread
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 4096

theorem mixed_presented_disk (p : ℕ) [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [Algebra K L] [IsAlgClosed L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ} [Nonempty (Fin n)]
    (a : E.parameters (Fin n)) (hc : E.goodParameters a) (good : chartGood a)
    (e : (Fin n → L) → E.ambientPoints L) (he : ContinuousAt e 0) (he0 : e 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin n → L) × (Fin n → L)), e (z.1 + z.2) = e z.1 + e z.2)
    (hd : HasFDerivAt (E.ambientCoord a ∘ e) (ContinuousLinearMap.id L (Fin n → L)) 0)
    (han : AnalyticAt L (E.ambientCoord a ∘ e) 0)
    (projective : ProjectiveEmbedding A) (P : E.points)
    (hP : DenseRange (fun m : ℤ => pointSupport A.variety
      (m • E.project (fieldSource K) P).toMul))
    (cor : corpetModel) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) :
    ∃ (m : ℕ) (f : A.variety.left ⟶ space (Veronese.Coord (Fin m)) K),
      IsClosedImmersion f ∧ f ≫ projection (Veronese.Coord (Fin m)) K = A.variety.hom ∧
      Nonempty (f ⁻¹ᵁ U K none) ∧
    ∃ (Z : E.total.left.Opens) (ρ : Type) (_ : Fintype ρ) (X : ρ → Γ(E.total.left,Z)),
      E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K none) = Z ∧
      IsAffineOpen Z ∧ Function.Surjective (MvPolynomial.aeval (R := K) X) ∧
      Q484.ChartPhysical.SourcePresentation E Z X ∧
    ∃ H δ : ℝ, 0 < H ∧ 0 < δ ∧ δ ≤ 1 ∧
      (∀ x y : Fin n → L, ‖x‖ ≤ δ → ‖y‖ ≤ δ → e (x + y) = e x + e y) ∧
      (∀ R : E.points, DenseRange (fun j : ℤ => pointSupport A.variety
        (j • E.project (fieldSource K) R).toMul) →
        ∃ (r : ℤ) (hx : pointSupport E.total (r • R).toMul ∈ Z),
          jetControl E a good e (receivingRegular E Z X hx) H δ) ∧
    ∃ W ∈ 𝓝 (0 : Fin n → L), ∃ V ∈ 𝓝 (0 : L),
    ∀ {T : Type} (v : Fin n → L) (w : T → L),
      (∀ t : L, ‖t‖ ≤ 1 → t • v ∈ W) → (∀ i, w i ∈ V) →
      (∀ u, ‖Sum.elim v w u‖ ≤ δ/2) ∧
      ∀ (N : ℕ) [NeZero N], ¬ p ∣ N → ∀ Y : E.ambientPoints L, N • Y = 0 →
        inChart ((projectAmbient E L Y).toMul.left ≫ f) none →
        ∀ t : L, ‖t‖ ≤ 1 → rowBound E Z X H (Y + e (t • v)) := by
  obtain ⟨m,u,i,hu,heq,hmem,hV,s,hs,q,hq,happ,a₀,b,t₀,w,Δ,hΔ,hdense,hbounds,hgen,
    haff,hall,f,closed,hf,hopen,hne⟩ := common_chart E projective
  let Z := E.projection.left ⁻¹ᵁ A.variety.left.basicOpen Δ
  let X := totalCoords E hV Δ s hs (localizedFamily Δ t₀ w)
  have inc : E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K none) = Z :=
    congrArg (fun V => E.projection.left ⁻¹ᵁ V) hopen
  have hn : Nonempty (A.variety.left.basicOpen Δ) := hopen ▸ hne
  obtain ⟨r₀,hx₀⟩ := receiving_multiple E P hP _ hn
  obtain ⟨H,δ,hH,hδ,hle,add,ctrl,small⟩ :=
    mixed_disk p L E a hc good e he he0 ha hd han f hf none
      (receivingRegular E Z X hx₀) inc.le haff hall cor dense hexp
  refine ⟨m,f,closed,hf,hne,Z,_,inferInstance,X,inc,haff,hall,
    .chart u i heq hmem q happ s hs Δ t₀ w hbounds,H,δ,hH,hδ,hle,add,?_,small⟩
  intro R hR
  obtain ⟨r,hx⟩ := receiving_multiple E R hR _ hn
  exact ⟨r,hx,rebase_control E a good e Z _ X H δ _ _ hx₀ hx ctrl⟩

#print axioms mixed_presented_disk
end Q484.ReceivingFull
