import JAB12N9A1
import JV10Compatible1802
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.Criterion MvPolynomial
open Q484.Division Q484.AddGauss Q484.Readout Q484.Geometry Q484.Local Q484.Main
open Q484.Projection.ProjectiveChart Q484.TangentBase Q484.Arch Q484.Spread
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000


theorem compatibleMarkedGridAB (p : ℕ) [Fact p.Prime]
    {K I : Type} [Field K] [NumberField K] [Fintype I] [Algebra K ℂ]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [Algebra K L] [IsAlgClosed L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (a : E.parameters (Fin n)) (hc : E.goodParameters a) (good : chartGood a)
    (e : (Fin n → L) → E.ambientPoints L) (he : ContinuousAt e 0) (he0 : e 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin n → L) × (Fin n → L)), e (z.1 + z.2) = e z.1 + e z.2)
    (hd : HasFDerivAt (E.ambientCoord a ∘ e) (ContinuousLinearMap.id L (Fin n → L)) 0)
    (han : AnalyticAt L (E.ambientCoord a ∘ e) 0)
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hf : f ≫ projection I K = A.variety.hom)
    (i : I) {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
    (C : RegularChart E.total base ρ) (hV : E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i) ≤ C.U)
    (haff : IsAffineOpen C.U) (gen : Function.Surjective (MvPolynomial.aeval (R := K) C.coord))
    (cor : corpetModel) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp)
    (log : E.points →+ (Fin n → L)) (hn : E.normalizedLog p a log)
    (R : E.points) (denseR : ∀ k : ℕ, 0 < k → DenseRange (fun m : ℤ => pointSupport A.variety
      (m • E.project (fieldSource K) (k • R)).toMul))
    (poly : MvPolynomial (Fin n) ℚ) (hpoly : poly ≠ 0) (hz : MvPolynomial.aeval (log R) poly = 0)
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra Ω L]
    [IsScalarTower K Ω L]
    [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    (hMilne : A.MilneFiniteFlat)
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (basis z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) :
    ∃ H δ : ℝ, 0 < H ∧ 0 < δ ∧ δ ≤ 1 ∧
      (∀ x y : Fin n → L, ‖x‖ ≤ δ → ‖y‖ ≤ δ → e (x + y) = e x + e y) ∧
      jetControl E a good e C H δ ∧

    ∃ (P : E.points) (g : MvPolynomial (Fin n) ℚ),
      DenseRange (fun m : ℤ => pointSupport A.variety
        (m • E.project (fieldSource K) P).toMul) ∧
      g ≠ 0 ∧ aeval (log P) g = 0 ∧
      e (log P) = restrictPoints E.total (fieldPointArrow K L) P ∧
      ∀ {N : ℕ} [NeZero N] (hM : A.MilneFiniteFlat) (hN : 0 < N) (prime : ¬ p ∣ N),
        ∃ Q₀ : fieldRows E.total Ω,
        N • Q₀ = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        ∃ Q : fieldRows E.total (levelField N Q₀),
          towerPoints K (levelField N Q₀) Ω E.total Q = Q₀ ∧
          ∃ label : (Fin n → ZMod N) →+ fieldRows E.total (levelField N Q₀),
          (∀ x, towerPoints K Ω ℂ E.total (towerPoints K (levelField N Q₀) Ω E.total (label x)) =
            periodValue (exp.comp basis.toLinearMap.toAddMonoidHom) N x) ∧
          Function.Injective label ∧ (∀ y, N • y = 0 → ∃ x, label x = y) ∧
          (∀ (ℓ : ℕ) [NeZero ℓ], ℓ ∣ N →
      ∃ small : (Fin n → ZMod ℓ) →+ fieldRows E.total (levelField N Q₀),
        Function.Injective small ∧
        (∀ x : Fin n → ℕ, (N / ℓ) • label (fun i => (x i : ZMod N)) =
          small (fun i => (x i : ZMod ℓ))) ∧
        ∀ {L : Type} [Field L] [Algebra K L] (σ : (levelField N Q₀) →ₐ[K] L)
          (x : Fin n → ℕ), (N / ℓ) • receivingPoints E σ (label (fun i => (x i : ZMod N))) =
            receivingPoints E σ (small (fun i => (x i : ZMod ℓ)))) ∧
          ∀ (W : Type) (σ : W → (levelField N Q₀) →ₐ[K] L),
          (∀ w, N • receivingPoints E (σ w) Q =
            restrictPoints E.total (fieldPointArrow K L) P) ∧
          (∀ w (x : FullGrid (Fin n) N), N • receivingPoints E (σ w) (gridBlock Q label x none) =
            x.1.val • restrictPoints E.total (fieldPointArrow K L) P) ∧
      ∃ b : W → Fin n → ZMod N,
        (∀ w (x : FullGrid (Fin n) N), receivingPoints E (σ w) (gridBlock Q label x none) =
          receivingPoints E (σ w) (gridBlock 0 label (discShear (b w) x) none) +
            e (((x.1.val : L)/N) • log P)) ∧
        ∀ accept : W → FullGrid (Fin n) N → Prop,
          (∀ w y, accept w y → ∀ j, inChart ((projectAmbient E L
            (receivingPoints E (σ w) (gridBlock 0 label y j))).toMul.left ≫ f) i) →
          (∀ w x, accept w (discShear (b w) x) → ∀ j, rowBound E C.U C.coord H
            (receivingPoints E (σ w) (gridBlock Q label x j))) ∧
          (∀ w y, accept w y → ∀ j, rowBound E C.U C.coord H
            (receivingPoints E (σ w) (gridBlock 0 label y j))) := by
  obtain ⟨H,δ,hH,hδ,hle,add,ctrl,P,g,hden,hg,hzero,heq,rows⟩ :=
    markedPeriodMilneGridAB (Ω := Ω) p L E a hc good e he he0 ha hd han f hf i C hV haff gen
      cor dense hexp log hn R denseR poly hpoly hz hMilne basis onto ker
  refine ⟨H,δ,hH,hδ,hle,add,ctrl,P,g,hden,hg,hzero,heq,?_⟩
  intro N inst hM hN prime
  obtain ⟨Q₀,hbase,Q,hq,label,hper,run⟩ := rows hM hN prime
  obtain ⟨other,hi,ho,hother,small⟩ := compatiblePeriodLabels1802 (N := N) E Q₀
    (towerPoints K Ω ℂ E.total) (towerPoints_injective K Ω ℂ E.total)
    (receiving_torsion_descends E Ω hM hN) basis exp onto ker
  have hequal : other = label := by
    apply AddMonoidHom.ext
    intro x
    apply towerPoints_injective K (levelField N Q₀) Ω E.total
    apply towerPoints_injective K Ω ℂ E.total
    exact (hother x).trans (hper x).symm
  subst other
  exact ⟨Q₀,hbase,Q,hq,label,hper,hi,ho,small,run⟩
end Q484.ReceivingFull
