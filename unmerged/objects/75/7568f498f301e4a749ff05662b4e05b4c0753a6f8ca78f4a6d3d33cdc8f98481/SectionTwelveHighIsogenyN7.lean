import Q484.Curve.SectionTwelveHighProductN7
import Q484.Curve.SectionTwelveFourIsogenyN7
import Q484.Curve.SectionTwelveRationalSplitN7
import Q484.Curve.SectionTwelvePointImageN7
import Q484.Curve.SectionTwelveFourClosed
import Q484.Curve.SectionTwelveFourHigh

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

theorem sectionTwelveHighIsogenyN7 (F : Type) [Field F] [CharZero F] [IsAlgClosed F]
    [Algebra.IsAlgebraic ℚ F] {I : Type} (e : I → ℕ) (Bfac : I → AbelianVariety ℚ)
    (B P : AbelianVariety ℚ) (ρ : ∀ j : Σ i, Fin (e i), P.variety ⟶ (Bfac j.1).variety)
    [∀ j, IsMonHom (ρ j)]
    (h : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (Bfac j.1).variety) P.variety ρ))
    (φ : B.variety ⟶ P.variety) [IsMonHom φ] [IsFinite φ.left] [Surjective φ.left]
    [Etale φ.left] (H : AbelianVariety F) (j : H.variety ⟶ (modelBaseObject B F).variety)
    [IsMonHom j] [IsClosedImmersion j.left] (low : I → Prop) [DecidablePred low]
    (image : ∀ y : (modelBaseObject P F).points,
      (∀ i b, low i → mapPoints (modelBaseObject P F) (modelBaseObject (Bfac i) F)
        ((Over.pullback (fieldSpecMap ℚ F)).map (ρ ⟨i,b⟩)) y = 0) ↔
      ∃ x ∈ subgroupPoints H (modelBaseObject B F) j,
        mapPoints (modelBaseObject B F) (modelBaseObject P F)
          ((Over.pullback (fieldSpecMap ℚ F)).map φ) x = y)
    (Z : Over (Spec (.of ℚ))) (i : Z ⟶ B.variety) [IsClosedImmersion i.left]
    [AlgebraicGeometry.IsReduced Z.left] [IsProper Z.hom]
    (iso : (Over.pullback (fieldSpecMap ℚ F)).obj Z ≅ H.variety)
    (hiso : iso.hom ≫ j = (Over.pullback (fieldSpecMap ℚ F)).map i) :
    ∃ (U : Over (Spec (.of ℚ))) (t : U ⟶ P.variety),
      IsClosedImmersion t.left ∧
      Nonempty (IsLimit (Fan.mk (f := fun j : {j : Σ i, Fin (e i) // ¬ low j.1} =>
        (Bfac j.val.1).variety) U (fun j => t ≫ ρ j.val))) ∧
      ∃ f : Z ⟶ U, f ≫ t = i ≫ φ ∧ IsFinite f.left ∧ Surjective f.left := by
  classical
  let D := Over.pullback (fieldSpecMap ℚ F)
  let A := modelBaseObject B F
  let T := modelBaseObject P F
  let high := fun y : T.points => ∀ i b, low i → mapPoints T (modelBaseObject (Bfac i) F)
    (D.map (ρ ⟨i,b⟩)) y = 0

  obtain ⟨r,mr,idem,hr⟩ := stollProductIdempotent e Bfac P ρ h (fun i => ¬ low i)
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
  obtain ⟨U,t,s,ct,red,prop,sur,hst,hts⟩ := sectionTwelveRationalSplitN7 P r idem
  refine ⟨U,t,ct,sectionTwelveHighProductN7 e Bfac P ρ h low r hr U t s hst hts,?_⟩
  have highT (v : T.points) : high v ↔ ∃ u : fieldSource F ⟶ D.obj U, u ≫ D.map t = v.toMul := by
    constructor
    · intro hv
      exact ⟨v.toMul ≫ D.map s,by rw [Category.assoc,← Functor.map_comp,hst,fixed v hv]⟩
    · rintro ⟨u,hu⟩
      have he : v.toMul ≫ D.map r = v.toMul := by
        rw [← hu,Category.assoc,← Functor.map_comp,← hst,← Category.assoc t s,hts,Category.id_comp]
      have hh := inside v.toMul
      rw [he] at hh
      exact hh
  have : IsFinite (i ≫ φ).left := by change IsFinite (i.left ≫ φ.left); infer_instance
  apply sectionTwelveFourIsogenyN7 F (i ≫ φ) t
  intro y
  rw [sectionTwelvePointImageN7 F (i ≫ φ) y, sectionTwelvePointImageN7 F t y]
  let v : T.points := Additive.ofMul (ambientBasePoint y)
  change iso.hom ≫ j = D.map i at hiso
  change (∃ x : fieldSource F ⟶ D.obj Z, x ≫ D.map (i ≫ φ) = v.toMul) ↔
    ∃ u : fieldSource F ⟶ D.obj U, u ≫ D.map t = v.toMul
  refine Iff.trans ?_ (highT v)
  refine Iff.trans ?_ (image v).symm
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨_,⟨Additive.ofMul (x ≫ iso.hom),rfl⟩,?_⟩
    apply Additive.toMul.injective
    change ((x ≫ iso.hom) ≫ j) ≫ D.map φ = v.toMul
    rw [Category.assoc x iso.hom j,hiso,Category.assoc,← Functor.map_comp]
    exact hx
  · rintro ⟨_,⟨z,rfl⟩,hz⟩
    refine ⟨z.toMul ≫ iso.inv,?_⟩
    rw [Functor.map_comp,← hiso,← Category.assoc,← Category.assoc,Category.assoc z.toMul iso.inv iso.hom,Iso.inv_hom_id,Category.comp_id]
    exact congrArg Additive.toMul hz

#print axioms sectionTwelveHighIsogenyN7
end Q484.Curve
