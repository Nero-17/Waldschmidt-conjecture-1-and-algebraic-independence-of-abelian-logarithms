import Q484.SignedFull.ActualTail
import Q484.MixedFull.GridSectionJets
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Filter Topology

open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.Division Q484.AddGauss Q484.Spread Q484.Readout Q484.TangentBase
noncomputable section
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open scoped Classical
open Q484.General

open Q484.HeightGrid Q484.Crystal
open scoped Classical in
theorem actual_tail_grid (p : ℕ) [Fact p.Prime]
    {K : Type} [Field K] [Algebra K ℂ]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (c : E.parameters (Fin n)) (hc : E.goodParameters c)
    (e : (Fin n → L) → E.ambientPoints L) (he : ContinuousAt e 0) (he0 : e 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin n → L) × (Fin n → L)), e (z.1 + z.2) = e z.1 + e z.2)
    (hd : HasFDerivAt (E.ambientCoord c ∘ e) (ContinuousLinearMap.id L (Fin n → L)) 0)
    (han : AnalyticAt L (E.ambientCoord c ∘ e) 0)
    {ρ : Type} [Fintype ρ] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ) (hU : IsAffineOpen C.U)
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) C.coord))
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : Q484.Arch.complexExponential E exp)
    (H prec : ℝ) (hH : 0 < H) (hprec : 0 ≤ prec) (hcst : H ≤ (2:ℝ)^prec) :
    letI := (sectionConstants C).toAlgebra
    ∀ D : Fin n → Derivation K Γ(E.total.left, C.U) Γ(E.total.left, C.U),
    SectionDirectionsL (E := E) C c hc (fun i => D i) →
    ∃ r : ℝ, 0 < r ∧ ∀ {F : Type} [Field F] [NumberField F] [CharZero F] [Algebra K F] (τ : F →ₐ[K] ℂ)
      {T : Type} {N : ℕ} [NeZero N] (hp : ¬ p ∣ N) (σ : F →ₐ[K] L)
      (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
      (Q : vectorPoints E T F) (z : vectorPoints E T L) (b : Fin n ⊕ T → ZMod N)
      {I J : Type} (row col : J → I) (scale : ℕ)
      (idx : Fin n → Option (MarkIndex I J)) (point : MarkParam I J → L),
      let v := chartArgument row col scale point ∘ idx
      (∀ t : L, ‖t‖ ≤ 1 → t • v ∈ Metric.ball 0 (r/2)) →
      (∀ j : ℕ, (j • z).1 = e (((j : L) / N) • v)) →
      (∀ (j : ℕ) u, receivingVector E T σ (j • Q + label u) =
        j • z + receivingVector E T σ (label (u + j • b))) →
      ∀ (x : FullGrid (Fin n ⊕ T) N) (a : Option (Fin n ⊕ T)),
      let y := (gridBlock 0 label (markAddEquiv b x) a).1
      let Y := (receivingVector E T σ (gridBlock Q label x a)).1
      Q484.Main.rowBound E C.U C.coord H (receivingPoints E σ y) →
      ∃ hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U,
      ∀ i : ρ,
      let P := layerPolynomial (sectionJet C (fun u => D u) y hy (C.coord i))
        ((mixedRowIndex x a : F) / N)
      let cut := ⌈41 * prec⌉₊
      let f := ∑ j ∈ Finset.range (cut + 1), P j
      ∃ hY : Y.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U,
      (chartSubstitution row col scale idx f).totalDegree ≤ cut * 2 ∧
      ‖sectionValue C.U (C.coord i) Y.toMul.left hY -
        MvPolynomial.eval point (MvPolynomial.map σ.toRingHom
          (chartSubstitution row col scale idx f))‖ ≤ (2:ℝ)^(-40*prec) := by
  letI := (sectionConstants C).toAlgebra
  intro D hD
  obtain ⟨r,hr,run⟩ := mixed_grid_section_jets p L E c hc e he he0 ha hd han C hU gen hexp H hH D hD
  refine ⟨r,hr,?_⟩
  intro F _ _ _ _ τ T N _ hp σ label Q z b I J row col scale idx point v small hz shift x a y Y bound
  obtain ⟨hy,all⟩ := run τ hp σ label Q z b v small hz shift x a bound
  refine ⟨hy,?_⟩
  intro i P cut f
  obtain ⟨hY,deg,hs,hb⟩ := all i
  exact ⟨hY,actual_tail_entry row col scale idx σ.toRingHom point P _ H prec hprec hcst deg hs hb⟩

#print axioms actual_tail_grid
end
end Q484.Mixed
