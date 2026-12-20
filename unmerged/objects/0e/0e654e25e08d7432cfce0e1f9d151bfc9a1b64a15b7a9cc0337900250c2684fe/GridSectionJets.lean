import Q484.Mixed.SectionJetRows
import Q484.MixedFull.MixedGoodGrid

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

def mixedRowIndex {I : Type} {N : ℕ} (x : FullGrid I N) : Option I → ℕ
  | none => x.1.val
  | some _ => 0

theorem mixed_grid_shift {K F L T I : Type} [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] {A : AbelianVariety K} (E : VectorExtension A)
    {N : ℕ} [NeZero N] (σ : F →ₐ[K] L)
    (label : (I → ZMod N) →+ vectorPoints E T F)
    (Q : vectorPoints E T F) (z : vectorPoints E T L) (b : I → ZMod N)
    (shift : ∀ (j : ℕ) u, receivingVector E T σ (j • Q + label u) =
      j • z + receivingVector E T σ (label (u + j • b)))
    (x : FullGrid I N) (a : Option I) :
    receivingVector E T σ (gridBlock Q label x a) =
      mixedRowIndex x a • z +
        receivingVector E T σ (gridBlock 0 label (markAddEquiv b x) a) := by
  rw [markAddEquiv_apply]
  cases a with
  | none => simpa only [gridBlock, mixedRowIndex, smul_zero, zero_add] using shift x.1.val x.2.1
  | some j => simp only [gridBlock, mixedRowIndex, zero_smul, zero_add]

open scoped Classical in
theorem mixed_grid_section_jets (p : ℕ) [Fact p.Prime]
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
    (H : ℝ) (hH : 0 < H) :
    letI := (sectionConstants C).toAlgebra
    ∀ D : Fin n → Derivation K Γ(E.total.left, C.U) Γ(E.total.left, C.U),
    SectionDirectionsL (E := E) C c hc (fun i => D i) →
    ∃ r : ℝ, 0 < r ∧ ∀ {F : Type} [Field F] [CharZero F] [Algebra K F] (τ : F →ₐ[K] ℂ)
      {T : Type} {N : ℕ} [NeZero N] (hp : ¬ p ∣ N) (σ : F →ₐ[K] L)
      (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
      (Q : vectorPoints E T F) (z : vectorPoints E T L) (b : Fin n ⊕ T → ZMod N)
      (v : Fin n → L) (_ : ∀ t : L, ‖t‖ ≤ 1 → t • v ∈ Metric.ball 0 (r/2))
      (_ : ∀ j : ℕ, (j • z).1 = e (((j : L) / N) • v))
      (_ : ∀ (j : ℕ) u, receivingVector E T σ (j • Q + label u) =
        j • z + receivingVector E T σ (label (u + j • b)))
      (x : FullGrid (Fin n ⊕ T) N) (a : Option (Fin n ⊕ T)),
      let y := (gridBlock 0 label (markAddEquiv b x) a).1
      let Y := (receivingVector E T σ (gridBlock Q label x a)).1
      Q484.Main.rowBound E C.U C.coord H (receivingPoints E σ y) →
      ∃ hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U,
      ∀ i : ρ,
      let P := layerPolynomial (sectionJet C (fun u => D u) y hy (C.coord i))
        ((mixedRowIndex x a : F) / N)
      ∃ hY : Y.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U, (∀ h, (P h).totalDegree ≤ h) ∧
      HasSum (fun h => MvPolynomial.eval v (MvPolynomial.map σ.toRingHom (P h)))
        (sectionValue C.U (C.coord i) Y.toMul.left hY) ∧
      ∀ h, ‖MvPolynomial.eval v (MvPolynomial.map σ.toRingHom (P h))‖ ≤ H * (1/2 : ℝ)^h := by
  letI := (sectionConstants C).toAlgebra
  intro D hD
  obtain ⟨r,hr,Hr⟩ := section_jet_rows p L E c hc e he he0 ha hd han C hU gen hexp H hH D hD
  refine ⟨r,hr,?_⟩
  intro F _ _ _ τ T N _ hp σ label Q z b v small hz shift x a y Y bound
  have hY : Y = e (((mixedRowIndex x a : L) / N) • v) + receivingPoints E σ y := by
    unfold Y
    rw [mixed_grid_shift E σ label Q z b shift x a, Prod.fst_add, hz]
    rfl
  obtain ⟨hy,hrows⟩ := Hr τ y σ bound
  refine ⟨hy,?_⟩
  rw [hY]
  intro i
  obtain ⟨deg,hm,hs,hb⟩ := hrows i N hp (mixedRowIndex x a) v small
  exact ⟨hm,deg,hs,hb⟩

end
end Q484.Mixed
