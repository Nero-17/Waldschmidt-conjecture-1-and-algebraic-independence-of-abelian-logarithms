import RowY
import Q484.ReceivingFull.MixedDisk
import JStage1630Rows
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.Criterion MvPolynomial
open Q484.Division Q484.AddGauss Q484.Readout Q484.Geometry Q484.Local Q484.Main
open Q484.Projection.ProjectiveChart Q484.TangentBase Q484.Arch Q484.Spread
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem commonMarkedGridDisk (p : ℕ) [Fact p.Prime]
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
    [IsScalarTower K Ω L] :
    ∃ H δ : ℝ, 0 < H ∧ 0 < δ ∧ δ ≤ 1 ∧
      (∀ x y : Fin n → L, ‖x‖ ≤ δ → ‖y‖ ≤ δ → e (x + y) = e x + e y) ∧
      jetControl E a good e C H δ ∧

    ∃ (P : E.points) (g : MvPolynomial (Fin n) ℚ),
      DenseRange (fun m : ℤ => pointSupport A.variety
        (m • E.project (fieldSource K) P).toMul) ∧
      g ≠ 0 ∧ aeval (log P) g = 0 ∧
      e (log P) = restrictPoints E.total (fieldPointArrow K L) P ∧
      ∀ {N : ℕ} [NeZero N] (hM : A.MilneFiniteFlat) (hN : 0 < N) (prime : ¬ p ∣ N)
        (D : IntermediateField K Ω) (Q₀ : fieldRows E.total Ω) (hdD : D = levelField N Q₀)
        (Q : fieldRows E.total D) (label : (Fin n → ZMod N) →+ fieldRows E.total D)
        (hQ : N • towerPoints K D Ω E.total Q = restrictPoints E.total (fieldPointArrow K Ω) P)
        (hi : Function.Injective label)
        (ho : ∀ y : fieldRows E.total D, N • y = 0 → ∃ x, label x = y)
        (W : Type) (σ : W → D →ₐ[K] L),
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
  obtain ⟨H,δ,hH,hδ,hle,add,ctrl,U₀,hU,V,hV',small⟩ :=
    mixed_disk p L E a hc good e he he0 ha hd han f hf i C hV haff gen cor dense hexp
  obtain ⟨P,g,hden,hg,hzero,heq,hw,hs⟩ :=
    small_mark E p a hc log hn R denseR poly hpoly hz e he he0 ha hd han U₀ hU
  refine ⟨H,δ,hH,hδ,hle,add,ctrl,P,g,hden,hg,hzero,heq,?_⟩
  intro N inst hM hN prime D Q₀ hdD Q label hQ hi ho W σ
  have disk := (small (log P) (fun t : Empty => t.elim) hw (fun t => t.elim)).2 N prime
  choose b hb using fun w => receiving_translation E hM hN P (log P) e
    (hs N prime).1 (hs N prime).2 D Q₀ hdD Q label hQ hi ho (σ w)
  have marked (w : W) (x : FullGrid (Fin n) N) :
      receivingPoints E (σ w) (gridBlock Q label x none) =
        receivingPoints E (σ w) (gridBlock 0 label (discShear (b w) x) none) +
          e (((x.1.val : L)/N) • log P) := by
    change receivingPoints E (σ w) (x.1.val • Q + label x.2.1) =
      receivingPoints E (σ w) (x.1.val • (0 : fieldRows E.total D) +
        label (x.2.1 + x.1.val • b w)) + e (((x.1.val : L)/N) • log P)
    rw [smul_zero, zero_add]
    exact (hb w).2.1 x.1.val x.2.1
  refine ⟨b,marked,?_⟩
  intro accept chart
  let inside := fun T : E.ambientPoints L => inChart ((projectAmbient E L T).toMul.left ≫ f) i
  exact ⟨grid_row_q_marked_parameter E p prime Q b C.U C.coord H σ label e he0 (log P)
    inside disk marked accept chart, grid_row_y_zero_parameter E C.U C.coord H σ label e he0
    (log P) inside disk accept chart⟩
end Q484.ReceivingFull
