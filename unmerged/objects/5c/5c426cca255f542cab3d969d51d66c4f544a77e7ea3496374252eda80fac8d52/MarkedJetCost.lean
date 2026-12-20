import Q484.MixedFull.JetPolynomialCost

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

theorem mixed_marked_jet_cost (p : ℕ) [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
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
    ∀ {U : Type} (W : Fin n → ρ → MvPolynomial ρ K) (q : U → MvPolynomial ρ K),
    (∀ i j, MvPolynomial.aeval C.coord (W i j) = D i (C.coord j)) →
    ∀ (d e₀ : ℕ) (Hq G : ℝ),
    (∀ u, (q u).totalDegree ≤ d) →
    (∀ i j, (W i j).totalDegree ≤ e₀) →
    jointEnvelope (K := K) (fun z => ∃ u j, (q u).coeff j = z) Hq →
    jointEnvelope (K := K) (fun z => ∃ i j a, (W i j).coeff a = z) G →
    (∀ J : ℕ,
      (∀ u (k : ↥(discIndices n J)), (mixedJetPoly W q u k.val).totalDegree ≤ d + J*e₀) ∧
      jointEnvelope (K := K) (fun z => ∃ u, ∃ k : ↥(discIndices n J), ∃ j,
        (mixedJetPoly W q u k.val).coeff j = z)
        (Q484.PositiveSection.zeroWordHeight ρ n J d e₀ Hq G)) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ {F : Type} [Field F] [CharZero F] [Algebra K F] (_ : F →ₐ[K] ℂ)
      {T : Type} {N : ℕ} [NeZero N] (_ : ¬ p ∣ N) (σ : F →ₐ[K] L)
      (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
      (Q : vectorPoints E T F) (z : vectorPoints E T L) (b : Fin n ⊕ T → ZMod N)
      (v : Fin n → L) (_ : ∀ t : L, ‖t‖ ≤ 1 → t • v ∈ Metric.ball 0 (r/2))
      (_ : ∀ j : ℕ, (j • z).1 = e (((j : L) / N) • v))
      (_ : ∀ (j : ℕ) u, receivingVector E T σ (j • Q + label u) =
        j • z + receivingVector E T σ (label (u + j • b)))
      (x : FullGrid (Fin n ⊕ T) N) (a : Option (Fin n ⊕ T)),
      let y := (gridBlock 0 label (markAddEquiv b x) a).1
      let Y := (gridBlock Q label x a).1
      Q484.Main.rowBound E C.U C.coord H (receivingPoints E σ y) →
      Q484.Main.rowBound E C.U C.coord H (receivingPoints E σ Y) →
      ∃ hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U,
      ∃ hY : Y.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U,
      let layers := fun i => layerPolynomial (sectionJet C (fun u => D u) y hy (C.coord i))
        ((mixedRowIndex x a : F) / N)
      let value := fun i h => MvPolynomial.eval v (MvPolynomial.map σ.toRingHom (layers i h))
      (∀ i h, (layers i h).totalDegree ≤ h) ∧
      (∀ i h, ‖value i h‖ ≤ H * (1/2 : ℝ)^h) ∧
      (∀ i, HasSum (value i) (σ (sectionValue C.U (C.coord i) Y.toMul.left hY))) ∧
      ∀ t k, σ (sectionJet C (fun u => D u) Y hY (MvPolynomial.aeval C.coord (q t)) k) =
        MvPolynomial.aeval (fun i => ∑' h, value i h) (mixedJetPoly W q t k) := by
  letI := (sectionConstants C).toAlgebra
  intro D hD U W q hW d e₀ Hq G hdq heW hq hw
  refine ⟨fun J => mixedJetPoly_cost W q J d e₀ Hq G hdq heW hq hw, ?_⟩
  obtain ⟨r,hr,Hr⟩ := mixed_grid_section_jets p L E c hc e he he0 ha hd han C hU gen hexp H hH D hD
  refine ⟨r,hr,?_⟩
  intro F _ _ _ τ T N _ hp σ label Q z b v small hz shift x a y Y by0 by1
  obtain ⟨hy,hrows⟩ := Hr τ hp σ label Q z b v small hz shift x a by0
  have hY : Y.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U := by
    have hmem := by1.1
    change Y.toMul.left ((Spec.map (CommRingCat.ofHom σ.toRingHom)) (⊥ : PrimeSpectrum L)) ∈ C.U at hmem
    exact (Subsingleton.elim (α := PrimeSpectrum F)
      ((Spec.map (CommRingCat.ofHom σ.toRingHom)) (⊥ : PrimeSpectrum L)) ⊥) ▸ hmem
  refine ⟨hy,hY,?_⟩
  intro layers value
  have hs (i : ρ) : HasSum (value i) (σ (sectionValue C.U (C.coord i) Y.toMul.left hY)) := by
    obtain ⟨hm,_,hi,_⟩ := hrows i
    change HasSum (value i) (σ.toRingHom (sectionValue C.U (C.coord i) Y.toMul.left hY))
    rw [← sectionValue_embedding σ.toRingHom C.U (C.coord i) Y.toMul.left hY]
    exact hi
  refine ⟨fun i => (hrows i).choose_spec.1,fun i => (hrows i).choose_spec.2.2,hs,?_⟩
  intro t k
  rw [show (fun i => ∑' h, value i h) =
    (fun i => σ (sectionValue C.U (C.coord i) Y.toMul.left hY)) from
      funext fun i => (hs i).tsum_eq]
  exact mixedJetPoly_section W q C D hW σ Y hY t k

end
end Q484.Mixed

