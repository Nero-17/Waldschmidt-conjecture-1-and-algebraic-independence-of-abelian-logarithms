import Q484.Curve.SectionTwelveEvaluation

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module MvPolynomial
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [Algebra k K] [IsAlgClosed K] {n r b : ℕ} {A : AbelianVariety k} {g : Fin r → A.points}

/-- §12.1, lines 4259–4272. The test uses any integral multiple of the rational
morphism. Its matrix is evaluated on the full-rank locus for the projected tuple. -/
theorem sectionTwelveEvaluationTest (main : allPlacesAbelianLogarithm)
    (D : A.parameters (Fin n)) (good : A.goodParameters D) (F : FamilyGeometry A g)
    (Γ : AddSubgroup A.points) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hd : Dense {z : K | IsAlgebraic ℚ_[p] z})
    (L : A.points →+ (Fin n → K)) (hn : A.normalizedLog p D L)
    (hg : Set.range g ⊆ Γ)
    (hs : Submodule.span K (L '' Set.range g) = Submodule.span K (L '' (Γ : Set A.points)))
    (m : ℕ) (P : F.B.points) (hm : 0 < m) (hP : mapPoints F.B F.P F.f P = m • F.point)
    (dense : F.B.cyclicDense P)
    (complement : ∀ (T X : AbelianVariety k) (i : X.variety ⟶ T.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (Z : AbelianVariety k) (j : X.variety ⟶ Z.variety)
        (r : Z.variety ⟶ X.variety) (q : Z.variety ⟶ T.variety),
          IsMonHom r ∧ IsMonHom q ∧ j ≫ r = 𝟙 _ ∧ j ≫ q = i ∧ Etale q.left)
    (H : StollSubgroups A → AbelianVariety k)
    (inc : ∀ i, (H i).variety ⟶ A.variety) [∀ i, IsMonHom (inc i)] [∀ i, IsClosedImmersion (inc i).left]
    (rep : ∀ i, subgroupPoints (H i) A (inc i) = i.val)
    (j : StollSubgroups A)
    (inside : ∀ v ∈ subgroupLie (H j) A (inc j) D,
      algebraMap k K ∘ v ∈ Submodule.span K (L '' (Γ : Set A.points)))
    (largest : ∀ i, (∀ v ∈ subgroupLie (H i) A (inc i) D,
      algebraMap k K ∘ v ∈ Submodule.span K (L '' (Γ : Set A.points))) →
      subgroupPoints (H i) A (inc i) ≤ subgroupPoints (H j) A (inc j))
    (Y : AbelianVariety k) (q : A.variety ⟶ Y.variety) [IsMonHom q] [Surjective q.left]
    (pb : IsPullback (inc j).left (H j).variety.hom q.left Y.origin.left)
    (E : Y.parameters (Fin b)) (he : Y.goodParameters E) :
    let π := fun t => F.f ≫ F.π t ≫ q
    let M := Matrix.of fun (i : Fin b) (t : Fin r) => MvPolynomial.C (m : k)⁻¹ *
      ∑ l : Fin F.d, MvPolynomial.C ((F.B.trivialExtension.coordinateMatrix F.C
        (F.B.trivial_goodParameters F.C F.good)
        (E.pull (π t) (MonObj.one_comp (X := fieldSource k) (π t)))) i l) * MvPolynomial.X l
    let U := Submodule.span ℚ (rationalTensor Y.points '' (mapPoints A Y q '' logPreimage Γ L K))
    let V := U.comap (sectionEvaluation F.B Y P)
    (∃ e : V ≃ₗ[ℚ] U, ∀ f : V, (e f).val = sectionEvaluation F.B Y P f.val) ∧
    ∃ l : F.B.points →+ (Fin F.d → K), F.B.normalizedLog p F.C l ∧
      ∀ z : TensorProduct ℤ ℚ (sectionTwelveOneHom F.B Y),
      ∀ (a : ℤ), a ≠ 0 → ∀ f : sectionTwelveOneHom F.B Y, a • z = rationalTensor _ f →
      letI : IsMonHom f.val.toMul := f.property
      let df := F.B.trivialExtension.coordinateMatrix F.C (F.B.trivial_goodParameters F.C F.good)
        (E.pull f.val.toMul (MonObj.one_comp (X := fieldSource k) f.val.toMul))
      (z ∈ V ↔ ∀ y : Fin F.d → k, finrank k (columnsAt M y) = finrank K (columnsAt M (l P)) →
        Matrix.toLin' df y ∈ columnsAt M y) := by
  intro π M U V
  constructor
  · obtain ⟨x,hx,eq,spans⟩ := stoll_matrix_at main D good F Γ p hd L hn hs
    have split := sigma_split_actual K p sigmaMilneFiniteFlat (sigmaComplementPolar complement)
    refine sectionEvaluation_equiv F.B Y P dense _ (stoll_lift_actual main D good F Γ p hd L hn
      x hx eq spans m P hm hP dense (fun R => split R F.B) H inc rep Y q ?_)
    intro i h
    rw [spans] at h
    exact (largest i h).trans (stoll_kernel_points (H j) A Y (inc j) q pb).ge
  obtain ⟨l,hl,ind⟩ := main k p K hd F.B F.d F.C F.good
  obtain ⟨logY,hy,_⟩ := main k p K hd Y b E he
  refine ⟨l,hl,?_⟩
  intro z a ha f hf
  letI : IsMonHom f.val.toMul := f.property
  have proj (t : Fin r) : mapPoints F.B Y (π t) P = m • mapPoints A Y q (g t) := by
    have e : mapPoints F.P A (F.π t) F.point = g t := congrArg Additive.ofMul (F.proj t)
    have h : mapPoints F.B Y (π t) P =
        mapPoints A Y q (mapPoints F.P A (F.π t) (mapPoints F.B F.P F.f P)) := by
      apply Additive.toMul.injective
      change P.toMul ≫ F.f ≫ F.π t ≫ q = ((P.toMul ≫ F.f) ≫ F.π t) ≫ q
      simp only [Category.assoc]
    rw [h,hP,map_nsmul,e,map_nsmul]
  have scale : z ∈ V ↔ a • z ∈ V := by
    constructor
    · exact fun hz => V.toAddSubgroup.zsmul_mem hz a
    intro hz
    rw [← Int.cast_smul_eq_zsmul ℚ] at hz
    simpa only [inv_smul_smul₀ (Int.cast_ne_zero.mpr ha : (a : ℚ) ≠ 0)] using
      V.smul_mem (a : ℚ)⁻¹ hz
  refine scale.trans ?_
  rw [hf]
  change sectionEvaluation F.B Y P (rationalTensor _ f) ∈ U ↔ _
  rw [sectionEvaluation_apply]
  have : IsProper (q.left ≫ Y.variety.hom) := by rw [Over.w]; infer_instance
  have : IsProper q.left := IsProper.of_comp q.left Y.variety.hom
  exact quotient_projected_arbitrary (H j) A F.B Y q (inc j) pb f.val.toMul D good
    F.C F.good E he p L hn l hl logY hy Γ P (ind P dense) π g hg hs m hm proj
    (fun w => inside _ ⟨w,rfl⟩)

end
end Q484.Curve

