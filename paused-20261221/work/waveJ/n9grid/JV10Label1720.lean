import JStage1705Milne
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.Criterion MvPolynomial
open Q484.Division Q484.AddGauss Q484.Readout Q484.Geometry Q484.Local Q484.Main
open Q484.Projection.ProjectiveChart Q484.TangentBase Q484.Arch Q484.Spread
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000


theorem descendLabels1720 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {A : AbelianVariety K} (E : VectorExtension A) {N n : ℕ} [NeZero N]
    (Q₀ : fieldRows E.total Ω) (a : (Fin n → ZMod N) →+ fieldRows E.total Ω)
    (hi : Function.Injective a) (ho : ∀ y, N • y = 0 → ∃ x, a x = y) :
    ∃ label : (Fin n → ZMod N) →+ fieldRows E.total (levelField N Q₀),
      (∀ x, towerPoints K (levelField N Q₀) Ω E.total (label x) = a x) ∧
      Function.Injective label ∧ (∀ y, N • y = 0 → ∃ x, label x = y) := by
  have ht (x : Fin n → ZMod N) : N • a x = 0 := by
    rw [← map_nsmul, show N • x = 0 by
      funext i
      simp [Pi.smul_apply,nsmul_eq_mul], map_zero]
  choose g hg using fun x => torsion_descends_to_level N Q₀ (a x) (ht x)
  have inj := towerPoints_injective K (levelField N Q₀) Ω E.total
  let label : (Fin n → ZMod N) →+ fieldRows E.total (levelField N Q₀) :=
    { toFun := g
      map_zero' := inj (by rw [hg,map_zero,map_zero])
      map_add' := fun x y => inj (by rw [hg,map_add,map_add,hg,hg]) }
  refine ⟨label,hg,?_,?_⟩
  · intro x y h
    apply hi
    rw [← hg x,← hg y]
    exact congrArg (towerPoints K (levelField N Q₀) Ω E.total) h
  · intro y hy
    obtain ⟨x,hx⟩ := ho (towerPoints K (levelField N Q₀) Ω E.total y)
      (by rw [← map_nsmul,hy,map_zero])
    exact ⟨x,inj ((hg x).trans hx)⟩

theorem labeledMilneGrid1720 (p : ℕ) [Fact p.Prime]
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
      ∀ {N : ℕ} [NeZero N] (hM : A.MilneFiniteFlat) (hN : 0 < N) (prime : ¬ p ∣ N),
        ∃ Q₀ : fieldRows E.total Ω,
        N • Q₀ = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        ∃ Q : fieldRows E.total (levelField N Q₀),
          towerPoints K (levelField N Q₀) Ω E.total Q = Q₀ ∧
          ∀ (a₀ : (Fin n → ZMod N) →+ fieldRows E.total Ω),
          Function.Injective a₀ → (∀ y, N • y = 0 → ∃ x, a₀ x = y) →
          ∃ label : (Fin n → ZMod N) →+ fieldRows E.total (levelField N Q₀),
          (∀ x, towerPoints K (levelField N Q₀) Ω E.total (label x) = a₀ x) ∧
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
    milneMarkedGridDisk (Ω := Ω) p L E a hc good e he he0 ha hd han f hf i C hV haff gen
      cor dense hexp log hn R denseR poly hpoly hz
  refine ⟨H,δ,hH,hδ,hle,add,ctrl,P,g,hden,hg,hzero,heq,?_⟩
  intro N inst hM hN prime
  obtain ⟨Q₀,hbase,Q,hq,run⟩ := rows hM hN prime
  refine ⟨Q₀,hbase,Q,hq,?_⟩
  intro a₀ hi ho
  obtain ⟨label,hext,hinj,honto⟩ := descendLabels1720 E Q₀ a₀ hi ho
  exact ⟨label,hext,run label hinj honto⟩
end Q484.ReceivingFull
