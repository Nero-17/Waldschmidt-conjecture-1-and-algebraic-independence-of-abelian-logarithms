import Q484.Curve.StollHomRank
import Q484.Curve.StollExactLieDimension
import Q484.Curve.HighQuotient

namespace Q484.Curve
open Q484.Geometry Q484.Rank Q484.Local Q484.Spread CategoryTheory AlgebraicGeometry Module TopologicalSpace
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski Lie.localAlgebra
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

theorem section_twelve_two_kernel (H A Y : AbelianVariety k)
    (i : H.variety ⟶ A.variety) [IsMonHom i] [Mono i.left]
    (π : A.variety ⟶ Y.variety) [IsMonHom π]
    (pb : IsPullback i.left H.variety.hom π.left Y.origin.left) :
    LinearMap.ker (factorDifferential Y A π) = LinearMap.range (factorDifferential A H i) := by
  apply le_antisymm
  · intro v hv
    have hp : tangentPoint (factorDifferential Y A π v) = tangentPoint v ≫ π.left :=
      (TraceTangent.projected_exists Y.variety A.variety Y.origin A.origin π
        (MonObj.one_comp (X := fieldSource k) π) v).choose_spec
    rw [LinearMap.mem_ker.mp hv,tangentPoint_zero_vector] at hp
    let t := pb.lift (tangentPoint v)
      (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom k k))) hp.symm
    have ht : t ≫ i.left = tangentPoint v := pb.lift_fst _ _ _
    have ht0 : dualZeroSection k ≫ t = H.origin.left := by
      apply (cancel_mono i.left).mp
      rw [Category.assoc,ht,tangentPoint_zero]
      exact congrArg (fun f : fieldSource k ⟶ A.variety => f.left)
        (show H.origin ≫ i = A.origin from MonObj.one_comp (X := fieldSource k) i) |>.symm
    obtain ⟨w,hw⟩ := tangentPoint_exists (A := H.variety) (e := H.origin) t ht0 (pb.lift_snd _ _ _)
    refine ⟨w,tangentPoint_injective ?_⟩
    have hi : tangentPoint (factorDifferential A H i w) = tangentPoint w ≫ i.left :=
      (TraceTangent.projected_exists A.variety H.variety A.origin H.origin i
        (MonObj.one_comp (X := fieldSource k) i) w).choose_spec
    rw [hi,hw,ht]
  · rintro _ ⟨w,rfl⟩
    exact LinearMap.mem_ker.mpr (highQuotientZero H A Y i π pb w)

variable (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)

/-- §12.2. The rank premise comes from §12.1. For every specified projective
embedding we retain both the coordinate ratios and the local divisor of the
inverse frame, identifying the pullback of O(1). The section bounds are the
two Riemann–Roch inputs. GGK is Theorem 1.1 and (1.1). -/
theorem section_twelve_two
    {c : ℕ → ℕ → ℝ} (ggk : GGKUniform stollVeryAmple c)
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
    (v : Y.points → J → k) (embedding : stollProjectiveEmbedding Y v) :
    ∃ w : J → C.left.functionField, (∀ x a, v (mapPoints A Y π (stollCurvePoints C A f x)) a ≠ 0 →
      w a ≠ 0 ∧ ∀ b, ∃ u : stollStalk C x,
        algebraMap (stollStalk C x) C.left.functionField u = w b / w a ∧
        stollResidue C x u = v (mapPoints A Y π (stollCurvePoints C A f x)) b /
          v (mapPoints A Y π (stollCurvePoints C A f x)) a) ∧
    ∃ R : Pts →₀ ℤ, (∀ x, ∃ i, v (mapPoints A Y π (stollCurvePoints C A f x)) i ≠ 0 ∧
      ∃ h : w i ≠ 0, R x = stollPrincipal C hxC uniformizer irr (Units.mk0 (w i) h)⁻¹ x) ∧
    stollLinearDegree v (Set.range (mapPoints A Y π ∘ stollCurvePoints C A f)) ≤ (stollDegree R).toNat ∧
    (commonZeros Γ (stollCurvePoints C A f) L K).Finite ∧
    ((commonZeros Γ (stollCurvePoints C A f) L K).ncard : ℝ) ≤
      (stollDegree R).toNat *
      (max 1 (c (n - finrank k (subgroupLie H A i D))
        (stollLinearDegree v (Set.range (mapPoints A Y π ∘ stollCurvePoints C A f))))) ^ (1 + finrank ℚ (stollHomSpace B Y)) := by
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
  have pol := stollVeryAmple_of_embedding Y v embedding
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
  refine ⟨stoll_linear_degree_le v (q ∘ e) inf _ divisor,?_⟩
  refine stoll_apply_ggk Γ L e q hf hq surj curve dim generate tr v embedding.1
    embedding.2.1 _ (finrank ℚ (stollHomSpace B Y)) divisor _ (le_max_left _ _) ?_ hr.1 hr.2
  intro Δ hΔ
  obtain ⟨N,z,H,count,cosets,cover⟩ := ggk.2 k Y _ pol _ closed irr Δ hΔ
  have trivialH (i : Fin N) : H i = ⊥ :=
    stoll_coset_trivial e q hf hq surj curve dim generate (z i) (H i)
      (cosets i).1 (cosets i).2.1 (tr (z i)) (cosets i).2.2
  refine ⟨Finset.univ.image z, fun _ => ⊥, ?_, ?_, ?_⟩
  · have hN : (Finset.univ.image z).card ≤ N := by
      simpa using (Finset.card_image_le (s := Finset.univ) (f := z))
    exact (Nat.cast_le.mpr hN).trans (count.trans
      (pow_le_pow_left₀ (ggk.1 _ _).le (le_max_right _ _) _))
  · intro y hy
    rw [cover] at hy
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
    have hm : y - z i ∈ H i := hi.1
    rw [trivialH] at hm
    exact ⟨z i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hm⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    simpa only [trivialH i] using cosets i

end Q484.Curve
