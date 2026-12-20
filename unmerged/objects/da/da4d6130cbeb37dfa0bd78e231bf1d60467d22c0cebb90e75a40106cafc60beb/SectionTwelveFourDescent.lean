import Q484.Curve.SectionTwelveFourClosed
import Q484.Curve.SectionTwelveFourHigh

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

/-- Apply the rational projector to the whole product, followed by the
rational inverse up to [n]. Its reduced closed image has geometric fibre H.
The input image equality is the final clause of sectionTwelveHighMilne. -/
theorem sectionTwelveFourHighDescent (F : Type) [Field F] [CharZero F] [IsAlgClosed F]
    [Algebra.IsAlgebraic ℚ F] {I : Type} (e : I → ℕ) (Bfac : I → AbelianVariety ℚ)
    (B P : AbelianVariety ℚ) (ρ : ∀ j : Σ i, Fin (e i), P.variety ⟶ (Bfac j.1).variety)
    [∀ j, IsMonHom (ρ j)]
    (h : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (Bfac j.1).variety) P.variety ρ))
    (φ : B.variety ⟶ P.variety) [IsMonHom φ] [IsFinite φ.left] [Surjective φ.left]
    [Etale φ.left] (H : AbelianVariety F) (j : H.variety ⟶ (modelBaseObject B F).variety)
    [IsMonHom j] [IsClosedImmersion j.left] (low : I → Prop)
    (image : ∀ y : (modelBaseObject P F).points,
      (∀ i b, low i → mapPoints (modelBaseObject P F) (modelBaseObject (Bfac i) F)
        ((Over.pullback (fieldSpecMap ℚ F)).map (ρ ⟨i,b⟩)) y = 0) ↔
      ∃ x ∈ subgroupPoints H (modelBaseObject B F) j,
        mapPoints (modelBaseObject B F) (modelBaseObject P F)
          ((Over.pullback (fieldSpecMap ℚ F)).map φ) x = y) :
    ∃ (Z : Over (Spec (.of ℚ))) (i : Z ⟶ B.variety) (q : P.variety ⟶ Z),
      IsClosedImmersion i.left ∧ AlgebraicGeometry.IsReduced Z.left ∧
      IsProper Z.hom ∧ Surjective q.left ∧ IsMonHom (q ≫ i) ∧
      ∃ iso : (Over.pullback (fieldSpecMap ℚ F)).obj Z ≅ H.variety,
        iso.hom ≫ j = (Over.pullback (fieldSpecMap ℚ F)).map i := by
  classical
  let D := Over.pullback (fieldSpecMap ℚ F)
  let A := modelBaseObject B F
  let T := modelBaseObject P F
  let high := fun y : T.points => ∀ i b, low i → mapPoints T (modelBaseObject (Bfac i) F)
    (D.map (ρ ⟨i,b⟩)) y = 0
  obtain ⟨ψ,mψ,n,hn,left,right,character⟩ := sectionTwelveFourHighImage F B P φ H j high image
  obtain ⟨r,mr,_,hr⟩ := stollProductIdempotent e Bfac P ρ h (fun i => ¬ low i)
  have components (i : I) (b : Fin (e i)) :
      D.map r ≫ D.map (ρ ⟨i,b⟩) = if ¬ low i then D.map (ρ ⟨i,b⟩) else 1 := by
    rw [← Functor.map_comp,hr]
    by_cases hi : ¬ low i
    · rw [if_pos hi,if_pos hi]
    · rw [if_neg hi,if_neg hi]
      exact Functor.map_one (Over.pullback (fieldSpecMap ℚ F))
  have inside (z : fieldSource F ⟶ T.variety) : high (Additive.ofMul (z ≫ D.map r)) := by
    intro i b hi
    apply Additive.toMul.injective
    change (z ≫ D.map r) ≫ D.map (ρ ⟨i,b⟩) = 1
    rw [Category.assoc,components,if_neg (not_not.mpr hi),MonObj.comp_one]
  have fixed (y : T.points) (hy : high y) : y.toMul ≫ D.map r = y.toMul := by
    apply Fan.IsLimit.hom_ext (modelProductBase F (fun j : Σ i, Fin (e i) => Bfac j.1) P ρ h)
    rintro ⟨i,b⟩
    change (y.toMul ≫ D.map r) ≫ D.map (ρ ⟨i,b⟩) = y.toMul ≫ D.map (ρ ⟨i,b⟩)
    rw [Category.assoc,components]
    by_cases hi : low i
    · rw [if_neg (not_not.mpr hi),MonObj.comp_one]
      exact congrArg Additive.toMul (hy i b hi).symm
    · rw [if_pos hi]
  have same (x : fieldSource F ⟶ A.variety) :
      (∃ y : fieldSource F ⟶ T.variety, y ≫ D.map (r ≫ ψ) = x) ↔
      ∃ y : fieldSource F ⟶ H.variety, y ≫ j = x := by
    constructor
    · rintro ⟨y,rfl⟩
      have mem := (character (Additive.ofMul (y ≫ D.map (r ≫ ψ)))).mpr
        ⟨_,inside y,congrArg Additive.ofMul (show (y ≫ D.map r) ≫ D.map ψ = y ≫ D.map (r ≫ ψ)
          by rw [Functor.map_comp,Category.assoc])⟩
      obtain ⟨z,hz⟩ := mem
      exact ⟨z.toMul,congrArg Additive.toMul hz⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨y,hy,he⟩ := (character (Additive.ofMul (z ≫ j))).mp ⟨Additive.ofMul z,rfl⟩
      refine ⟨y.toMul,?_⟩
      rw [Functor.map_comp,← Category.assoc,fixed y hy]
      exact congrArg Additive.toMul he
  obtain ⟨Z,i,q,cl,red,prop,sur,eq,iso⟩ := sectionTwelveFourClosedImage F P B (r ≫ ψ) H j same
  exact ⟨Z,i,q,cl,red,prop,sur,by rw [eq]; infer_instance,iso⟩

end Q484.Curve
