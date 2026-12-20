import Q484.Curve.SectionTwelveTwo
import Q484.Curve.SectionTwelveDegree
namespace Q484.Curve
open Q484.Geometry Q484.Rank Q484.Local Q484.Spread CategoryTheory AlgebraicGeometry Module TopologicalSpace
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski Lie.localAlgebra
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)

/-- §12.2. The rank premise comes from §12.1. For every specified projective
embedding we retain both the coordinate ratios and the local divisor of the
inverse frame, identifying the pullback of O(1). The section bounds are the
two Riemann–Roch inputs. GGK is Theorem 1.1 and (1.1). -/
theorem sectionTwelveDegreeGGK
    {ample : ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F]
      (P : AbelianVariety F), (Set P.points → ℕ) → Prop}
    {c : ℕ → ℕ → ℝ} (ggk : GGKUniform ample c)
    {K J : Type} [Fintype J] [Algebra.IsAlgebraic ℚ k]
    [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {n : ℕ}
    (A Y : AbelianVariety k) (f : C ⟶ A.variety) (π : A.variety ⟶ Y.variety)
    [IsMonHom π] [LocallyOfFiniteType π.left] [Surjective π.left]
    (hxC : topologicalKrullDim C.left ≤ 1)
    (H B : AbelianVariety k) (i : H.variety ⟶ A.variety) [IsMonHom i] [Mono i.left]
    (pb : IsPullback i.left H.variety.hom π.left Y.origin.left)
    (D : A.parameters (Fin n)) (good : A.goodParameters D)
    (threshold : 2 ≤ n - finrank k (subgroupLie H A i D))
    (gen : ∀ (Z : Over (Spec (.of k))) [GrpObj Z] [IsCommMonObj Z]
      (i : Z ⟶ A.variety) [IsMonHom i] [IsClosedImmersion i.left],
      (∀ x y, ∃ z : fieldSource k ⟶ Z, z ≫ i =
        (stollCurvePoints C A f x - stollCurvePoints C A f y).toMul) → Surjective i.left)
    (Γ : AddSubgroup A.points) (L : A.points →+ (Fin n → K))
    (hr : FiniteDimensional ℚ (Submodule.span ℚ (rationalTensor Y.points '' (mapPoints A Y π '' logPreimage Γ L K))) ∧
      finrank ℚ (Submodule.span ℚ (rationalTensor Y.points '' (mapPoints A Y π '' logPreimage Γ L K))) ≤ finrank ℚ (stollHomSpace B Y))
    [Algebra k C.left.functionField]
    [∀ x : Pts, IsDiscreteValuationRing (stollStalk C x)]

    [∀ x : Pts, IsScalarTower k (stollStalk C x) C.left.functionField]
    (uniformizer : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (uniformizer x))

    (emptySection : ∃ D, stollSections C uniformizer irr D = ⊥)
    (existsSection : ∃ bound : ℤ, ∀ D, bound ≤ stollDegree D → stollSections C uniformizer irr D ≠ ⊥)
    (v : Y.points → J → k) (embedding : stollProjectiveEmbedding Y v)
    (deg : Set Y.points → ℕ) (pol : ample k Y deg)
    (lengths : ((J → k) →ₗ[k] k) → Y.points →₀ ℕ)
    (bezout : let Z := Set.range (mapPoints A Y π ∘ stollCurvePoints C A f);
      ∀ l : (J → k) →ₗ[k] k, (∃ y ∈ Z, l (v y) ≠ 0) →
        (∀ y, lengths l y ≠ 0 ↔ y ∈ Z ∧ l (v y) = 0) ∧
        ∑ y ∈ (lengths l).support, lengths l y = deg Z)
    (bertini : ∃ l : (J → k) →ₗ[k] k,
      (∃ y ∈ Set.range (mapPoints A Y π ∘ stollCurvePoints C A f), l (v y) ≠ 0) ∧
      ∀ y, lengths l y ≤ 1) :
    ∃ w : J → C.left.functionField, (∀ x a, v (mapPoints A Y π (stollCurvePoints C A f x)) a ≠ 0 →
      w a ≠ 0 ∧ ∀ b, ∃ u : stollStalk C x,
        algebraMap (stollStalk C x) C.left.functionField u = w b / w a ∧
        stollResidue C x u = v (mapPoints A Y π (stollCurvePoints C A f x)) b /
          v (mapPoints A Y π (stollCurvePoints C A f x)) a) ∧
    ∃ R : Pts →₀ ℤ, (∀ x, ∃ i, v (mapPoints A Y π (stollCurvePoints C A f x)) i ≠ 0 ∧
      ∃ h : w i ≠ 0, R x = stollPrincipal C hxC uniformizer irr (Units.mk0 (w i) h)⁻¹ x) ∧
    deg (Set.range (mapPoints A Y π ∘ stollCurvePoints C A f)) ≤ (stollDegree R).toNat ∧
    (commonZeros Γ (stollCurvePoints C A f) L K).Finite ∧
    ((commonZeros Γ (stollCurvePoints C A f) L K).ncard : ℝ) ≤
      (stollDegree R).toNat *
      (max 1 (c (n - finrank k (subgroupLie H A i D))
        (deg (Set.range (mapPoints A Y π ∘ stollCurvePoints C A f))))) ^ (1 + finrank ℚ (stollHomSpace B Y)) := by
  classical
  have kerEq := section_twelve_two_kernel H A Y i π pb
  have dimEq := stoll_exact_lie_dimension K p A H Y i π D good kerEq
  have edim : n - finrank k (subgroupLie H A i D) = finrank k (lieSpace Y.variety Y.origin) := by omega
  have hy := stoll_lie_dimension K p Y (by omega)
  rw [edim]
  letI := stoll_points_t1 Y
  letI := stoll_points_irreducible C
  obtain ⟨hf,hq,surj,tr⟩ := stoll_scheme_maps C A Y f π
  obtain ⟨curve,dim⟩ := stoll_scheme_dimensions C Y hxC hy
  have generate := stoll_scheme_generate C A f gen
  let q := mapPoints A Y π
  let e := stollCurvePoints C A f
  have param (x : Pts) : stollResidue C x (uniformizer x) = 0 := by
    have sur : Function.Surjective (stollResidue C x).toRingHom := fun a =>
      ⟨algebraMap k (stollStalk C x) a,(stollResidue C x).commutes a⟩
    letI := IsLocalHom.of_surjective (stollResidue C x).toRingHom sur
    by_contra h
    exact (irr x).not_isUnit (isUnit_of_map_unit (stollResidue C x).toRingHom (uniformizer x) (isUnit_iff_ne_zero.mpr h))
  obtain ⟨w,chart⟩ := stoll_chart_of_projection C A Y f π v embedding
  obtain ⟨R,href,divisor⟩ := stoll_projective_divisor C uniformizer irr (stollResidue C) param
    (stollPrincipal C hxC uniformizer irr)
    (stollPrincipal_productFormula_existence C hxC uniformizer irr emptySection existsSection)
    (stollPrincipal_mul C hxC uniformizer irr)
    (stollPrincipal_normalized C hxC uniformizer irr) w (fun x => v (q (e x))) (fun x => embedding.1 _) chart
  refine ⟨w,chart,R,href,?_⟩

  have closed : IsClosed (Set.range (q ∘ e)) := by
    have eq : q ∘ e = stollCurvePoints C Y (f ≫ π) := by
      funext x
      apply Additive.toMul.injective
      exact Category.assoc x f π
    rw [eq]
    exact stoll_points_closed C Y _
  have irr : IsIrreducible (Set.range (q ∘ e)) := by
    simpa only [Set.image_univ] using
      ((IrreducibleSpace.isIrreducible_univ Pts).image (q ∘ e) (hq.comp hf).continuousOn)
  have inf := stoll_image_infinite (q ∘ e) irr (stoll_moving e q hq surj dim generate)
  have compare := sectionTwelveDegree v (Set.range (q ∘ e)) inf (deg (Set.range (q ∘ e))) lengths bezout bertini
  refine ⟨compare.ge.trans (stoll_linear_degree_le v (q ∘ e) inf _ divisor),?_⟩
  exact stoll_apply_uniform_ggk ggk Y deg pol Γ L e q hf hq surj closed curve dim generate
    v embedding.1 embedding.2.1 _ (finrank ℚ (stollHomSpace B Y)) divisor hr.1 hr.2

end Q484.Curve
