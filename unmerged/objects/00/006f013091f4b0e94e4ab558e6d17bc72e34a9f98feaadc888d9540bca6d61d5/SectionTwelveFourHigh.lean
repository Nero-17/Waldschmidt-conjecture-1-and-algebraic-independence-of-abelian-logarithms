import Q484.Curve.StollHighCp
import Q484.Curve.ModelMapEquivariant
import Q484.Curve.FieldProjectionDescent

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable (F : Type) [Field F] [CharZero F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]

/-- A rational inverse up to multiplication, obtained by descent from geometric points. -/
theorem sectionTwelveFourInverse (B P : AbelianVariety ℚ)
    (φ : B.variety ⟶ P.variety) [IsMonHom φ] [IsFinite φ.left] [Surjective φ.left]
    [Etale φ.left] :
    let A := modelBaseObject B F
    let T := modelBaseObject P F
    let f := mapPoints A T ((Over.pullback (fieldSpecMap ℚ F)).map φ)
    ∃ (ψ : P.variety ⟶ B.variety) (_ : IsMonHom ψ) (n : ℕ), 0 < n ∧
      let u := mapPoints T A ((Over.pullback (fieldSpecMap ℚ F)).map ψ)
      (∀ x, u (f x) = n • x) ∧ (∀ y, f (u y) = n • y) := by
  let A := modelBaseObject B F
  let T := modelBaseObject P F
  let v := (Over.pullback (fieldSpecMap ℚ F)).map φ
  let f := mapPoints A T v
  obtain ⟨_,hf,hs,he⟩ := model_etale_base F B P φ
  obtain ⟨n,g,w,hn,mg,hg,hw,hw'⟩ := quotient_isogeny_inverse A T v
  let u := mapPoints T A g
  have left (x : A.points) : u (f x) = n • x := by
    apply Additive.toMul.injective
    change (x.toMul ≫ v) ≫ g = (n • x).toMul
    rw [Category.assoc,hg,A.multiplication_apply,natCast_zsmul]
  letI := modelAction A B (modelBaseIso B F)
  letI := modelAction T P (modelBaseIso P F)
  have equiv (σ : F ≃ₐ[ℚ] F) (y : T.points) : u (σ • y) = σ • u y := by
    obtain ⟨x,rfl⟩ := mapPoints_surjective A T v y
    have h : f (σ • x) = σ • f x := modelMap_equivariant A B (modelBaseIso B F)
      T P (modelBaseIso P F) v φ (by change v ≫ 𝟙 _ = 𝟙 _ ≫ v; rw [Category.comp_id,Category.id_comp]) σ x
    change u (σ • f x) = σ • u (f x)
    rw [← h,left,left,smul_comm σ n]
  let a := modelPointEquiv A B (modelBaseIso B F)
  let t := modelPointEquiv T P (modelBaseIso P F)
  have tr (y : P.pointsOver F) : fieldPointAction P B F g y = a (u (t.symm y)) := by
    change Additive.ofMul (ambientForgetPoint (ambientBasePoint y.toMul ≫ g)) =
      Additive.ofMul (ambientForgetPoint (((ambientBasePoint y.toMul ≫ 𝟙 _) ≫ g) ≫ 𝟙 _))
    rw [Category.comp_id,Category.comp_id]
  have desc (σ : F ≃ₐ[ℚ] F) (y : P.pointsOver F) :
      fieldPointAction P B F g (σ • y) = σ • fieldPointAction P B F g y := by
    have h := equiv σ (t.symm y)
    change u (t.symm (σ • t (t.symm y))) = a.symm (σ • a (u (t.symm y))) at h
    rw [AddEquiv.apply_symm_apply] at h
    rw [tr,tr,h,AddEquiv.apply_symm_apply]
  obtain ⟨ψ,mψ,eψ⟩ := fieldProjectionDescent P B F g desc
  refine ⟨ψ,mψ,n,hn,?_⟩
  have eq : mapPoints T A ((Over.pullback (fieldSpecMap ℚ F)).map ψ) = u := by
    apply AddMonoidHom.ext
    intro y
    apply Additive.toMul.injective
    exact congrArg (fun z => y.toMul ≫ z) eψ
  change (∀ x, mapPoints T A ((Over.pullback (fieldSpecMap ℚ F)).map ψ) (f x) = n • x) ∧
    (∀ y, f (mapPoints T A ((Over.pullback (fieldSpecMap ℚ F)).map ψ) y) = n • y)
  rw [eq]
  refine ⟨left,fun y => ?_⟩
  exact (congrArg f (hw y)).trans (hw' y)

/-- The last clause of stollHighCp now identifies H with the image of the
high factors under a morphism over ℚ. Both compositions act by [n]. -/
theorem sectionTwelveFourHighImage (B P : AbelianVariety ℚ)
    (φ : B.variety ⟶ P.variety) [IsMonHom φ] [IsFinite φ.left] [Surjective φ.left]
    [Etale φ.left] (H : AbelianVariety F) (j : H.variety ⟶ (modelBaseObject B F).variety)
    [IsMonHom j] (high : (modelBaseObject P F).points → Prop)
    (image : ∀ y, high y ↔ ∃ x ∈ subgroupPoints H (modelBaseObject B F) j,
      mapPoints (modelBaseObject B F) (modelBaseObject P F)
        ((Over.pullback (fieldSpecMap ℚ F)).map φ) x = y) :
    let A := modelBaseObject B F
    let T := modelBaseObject P F
    let f := mapPoints A T ((Over.pullback (fieldSpecMap ℚ F)).map φ)
    ∃ (ψ : P.variety ⟶ B.variety) (_ : IsMonHom ψ) (n : ℕ), 0 < n ∧
      let u := mapPoints T A ((Over.pullback (fieldSpecMap ℚ F)).map ψ)
      (∀ x, u (f x) = n • x) ∧ (∀ y, f (u y) = n • y) ∧
      ∀ x, x ∈ subgroupPoints H A j ↔ ∃ y, high y ∧ u y = x := by
  let A := modelBaseObject B F
  let T := modelBaseObject P F
  let f := mapPoints A T ((Over.pullback (fieldSpecMap ℚ F)).map φ)
  obtain ⟨ψ,mψ,n,hn,left,right⟩ := sectionTwelveFourInverse F B P φ
  refine ⟨ψ,mψ,n,hn,left,right,fun x => ?_⟩
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨hf,hflat⟩ := sigmaMilneFiniteFlat H n hn
    have := H.finite_flat_onto (H.multiplication n).left
    obtain ⟨w,rfl⟩ := H.multiplication_surjective n z
    refine ⟨f (mapPoints H A j w),(image _).mpr ⟨_,⟨w,rfl⟩,rfl⟩,?_⟩
    exact (left _).trans (map_nsmul (mapPoints H A j) n w).symm
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨z,hz,rfl⟩ := (image y).mp hy
    rw [left]
    exact (subgroupPoints H A j).nsmul_mem hz n

end Q484.Curve

