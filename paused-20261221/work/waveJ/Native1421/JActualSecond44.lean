import JActual44
namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

/-- Apply the rational projector to the whole product, followed by the
rational inverse up to [n]. Its reduced closed image has geometric fibre H.
The input image equality is the final clause of sectionTwelveHighMilne. -/
theorem secondActual44HighDescent (F : Type) [Field F] [CharZero F] [IsAlgClosed F]
    [Algebra.IsAlgebraic ℚ F] {I : Type} (e : I → ℕ) (Bfac : I → AbelianVariety ℚ)
    (B P : AbelianVariety ℚ) (ρ : ∀ j : Σ i, Fin (e i), P.variety ⟶ (Bfac j.1).variety)
    [∀ j, IsMonHom (ρ j)]
    (h : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (Bfac j.1).variety) P.variety ρ))
    (φ : B.variety ⟶ P.variety) [IsMonHom φ] [IsFinite φ.left] [Surjective φ.left]
    [Etale φ.left] (H : AbelianVariety F) (j : H.variety ⟶ (modelBaseObject B F).variety)
    [IsMonHom j] [IsClosedImmersion j.left] (low : I → Prop)
    (imageProduct :
      Set.range (fun x : ↥(subgroupPoints H (modelBaseObject B F) j) =>
        mapPoints (modelBaseObject B F) (modelBaseObject P F)
          ((Over.pullback (fieldSpecMap ℚ F)).map φ) x.val) =
      {y : (modelBaseObject P F).points |
        ∀ z : Σ i, Fin (e i), low z.1 → mapPoints (modelBaseObject P F) (modelBaseObject (Bfac z.1) F)
          ((Over.pullback (fieldSpecMap ℚ F)).map (ρ z)) y = 0}) :
    ∃ (Z : Over (Spec (.of ℚ))) (i : Z ⟶ B.variety) (q : P.variety ⟶ Z),
      IsClosedImmersion i.left ∧ AlgebraicGeometry.IsReduced Z.left ∧
      IsProper Z.hom ∧ Surjective q.left ∧ IsMonHom (q ≫ i) ∧
      ∃ iso : (Over.pullback (fieldSpecMap ℚ F)).obj Z ≅ H.variety,
        iso.hom ≫ j = (Over.pullback (fieldSpecMap ℚ F)).map i := by
  apply actual44HighDescent F e Bfac B P ρ h φ H j low
  intro y
  have hy := Set.ext_iff.mp imageProduct y
  constructor
  · intro hzero
    obtain ⟨x,hx⟩ := hy.mpr hzero
    exact ⟨x.val,x.property,hx⟩
  · rintro ⟨x,hx,hxy⟩
    exact hy.mp ⟨⟨x,hx⟩,hxy⟩

end Q484.Curve
