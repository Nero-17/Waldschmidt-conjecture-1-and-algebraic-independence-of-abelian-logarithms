import Q484.HeightFull.DescendLift
import Q484.Geometry.Lift
import Q484.Curve.SectionTwelveFourDescent
import Q484.Curve.SectionTwelveHighMilne

namespace Q484.Curve
open Q484.HeightFull
open scoped Matrix TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
open Q484.Local CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
variable {F : Type} [Field F]

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 9000000 in
theorem sectionTwelveFourGroupN7 [CharZero F] [IsAlgClosed F]
    {I : Type} [Fintype I] (e : I → ℕ) [Countable F] [Algebra.IsAlgebraic ℚ F]
    (B₀ : AbelianVariety ℚ) (Bfac : I → AbelianVariety ℚ) {g : ℕ}
    (basis : Basis (Fin g) F (lieSpace (modelBaseObject B₀ F).variety (modelBaseObject B₀ F).origin))
    (p : ℕ) [Fact p.Prime] (embedding : F →+* PadicComplex p)
    (orth : ∀ i j, i ≠ j → ∀ g : (Bfac i).variety ⟶ (Bfac j).variety, ∀ [IsMonHom g], g = 1)
    (complement : ∀ (P X : AbelianVariety F) (i : X.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (Z : AbelianVariety F) (j : X.variety ⟶ Z.variety)
        (r : Z.variety ⟶ X.variety) (q : Z.variety ⟶ P.variety),
          IsMonHom r ∧ IsMonHom q ∧ j ≫ r = 𝟙 _ ∧ j ≫ q = i ∧ Etale q.left)
    (main : allPlacesAbelianLogarithm)
    (positive : ∀ i, 0 < Module.finrank F (lieSpace (modelBaseObject (Bfac i) F).variety (modelBaseObject (Bfac i) F).origin))
    (simple : ∀ i, modelSimple (modelBaseObject (Bfac i) F) (Bfac i) (modelBaseIso (Bfac i) F))
    -- Milne, Abelian Varieties, Theorem 12.5 applied to End over F.
    [∀ i, Module.Finite ℤ ↥(fieldEndRing (modelBaseObject (Bfac i) F) F)]
    [∀ i, Module.Finite ℤ (Bfac i).points]
    (P : AbelianVariety ℚ) (ρ : ∀ j : Σ i, Fin (e i), P.variety ⟶ (Bfac j.1).variety)
    [∀ j, IsMonHom (ρ j)]
    (h : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (Bfac j.1).variety) P.variety ρ))
    (φ : B₀.variety ⟶ P.variety) [IsMonHom φ] [IsFinite φ.left] [Surjective φ.left] [Etale φ.left]
    :
    letI := embedding.toAlgebra
    let A₀ := modelBaseObject B₀ F
    let iso₀ := modelBaseIso B₀ F
    let d := fun i => finrank F (lieSpace (modelBaseObject (Bfac i) F).variety (modelBaseObject (Bfac i) F).origin)
    let π := fun i (b : Fin (e i)) => (Over.pullback (fieldSpecMap ℚ F)).map (φ ≫ ρ ⟨i,b⟩)
    letI : ∀ i b, IsMonHom (π i b) := fun i b => by unfold π; infer_instance
    let log₀ := A₀.basisLog basis p (PadicComplex p)
    ∃ (C₀ : A₀.parameters (Fin g)) (good₀ : A₀.goodParameters C₀),
      (∀ v i, Lie.eval A₀.variety A₀.origin v (C₀.germ i) = basis.repr v i) ∧
    ∃ Cfac : ∀ i, (modelBaseObject (Bfac i) F).parameters (Fin (d i)),
      (∀ i, (modelBaseObject (Bfac i) F).goodParameters (Cfac i)) ∧
    ∃ Jbase : (Fin g → F) ≃ₗ[F] (∀ i, Fin (e i) → Fin (d i) → F),
      (∀ k i b l, Jbase (Pi.single k 1) i b l =
        (A₀.trivialExtension.coordinateMatrix C₀
          (A₀.trivial_goodParameters C₀ good₀) ((Cfac i).pull (π i b)
            (MonObj.one_comp (X := fieldSource F) (π i b)))) l k) ∧
      let V := stollFixed A₀ (modelInclusion A₀ B₀ iso₀).range log₀
      (∀ v, v ∈ V ↔ ∀ i, finrank ℤ (Bfac i).points < d i → Jbase v i = 0) ∧
      ((∀ i, finrank ℤ (Bfac i).points < d i) → V = ⊥) ∧
      ∃ (H : AbelianVariety F) (j : H.variety ⟶ A₀.variety) (_ : IsMonHom j),
        IsClosedImmersion j.left ∧ subgroupLie H A₀ j C₀ = V ∧
        (∀ (X : AbelianVariety F) (u : X.variety ⟶ A₀.variety) [IsMonHom u],
          subgroupLie X A₀ u C₀ ≤ V → subgroupPoints X A₀ u ≤ subgroupPoints H A₀ j) ∧
        (∀ y : (modelBaseObject P F).points,
          (∀ i b, finrank ℤ (Bfac i).points < d i →
            mapPoints (modelBaseObject P F) (modelBaseObject (Bfac i) F) ((Over.pullback (fieldSpecMap ℚ F)).map (ρ ⟨i,b⟩)) y = 0) ↔
          ∃ x ∈ subgroupPoints H A₀ j, mapPoints A₀ (modelBaseObject P F) ((Over.pullback (fieldSpecMap ℚ F)).map φ) x = y) ∧
        ∃ (Z : Over (Spec (.of ℚ))) (i : Z ⟶ B₀.variety) (q : P.variety ⟶ Z),
          IsClosedImmersion i.left ∧ AlgebraicGeometry.IsReduced Z.left ∧
          IsProper Z.hom ∧ Surjective q.left ∧ IsMonHom (q ≫ i) ∧
          (∃ (_ : GrpObj Z) (_ : IsCommMonObj Z), IsMonHom i) ∧
          ∃ iso : (Over.pullback (fieldSpecMap ℚ F)).obj Z ≅ H.variety,
            iso.hom ≫ j = (Over.pullback (fieldSpecMap ℚ F)).map i := by
  classical
  letI := embedding.toAlgebra
  obtain ⟨C,good,hc,Cfac,hfac,J,hJ,fixed,low,H,j,mj,cl,lie,mx,image⟩ :=
    sectionTwelveHighMilne e B₀ Bfac basis p embedding orth complement main positive simple P ρ h φ
  refine ⟨C,good,hc,Cfac,hfac,J,hJ,fixed,low,H,j,mj,cl,lie,mx,image,?_⟩
  obtain ⟨Z,i,q,ci,red,prop,sur,mq,iso,hiso⟩ := sectionTwelveFourHighDescent F e Bfac B₀ P ρ h φ H j
    (fun i => finrank ℤ (Bfac i).points <
      finrank F (lieSpace (modelBaseObject (Bfac i) F).variety (modelBaseObject (Bfac i) F).origin)) image

  refine ⟨Z,i,q,ci,red,prop,sur,mq,?_,iso,hiso⟩
  have : IsProper (q.left ≫ Z.hom) := by rw [Over.w q]; infer_instance
  have : IsProper q.left := IsProper.of_comp q.left Z.hom
  have lift (x : Over.mk (fieldSpecMap ℚ F) ⟶ Z) :
      ∃ y : Over.mk (fieldSpecMap ℚ F) ⟶ P.variety, y ≫ q = x := by
    obtain ⟨y,hy⟩ := lift_geometric_point q.left x.left
    have hw : y ≫ P.variety.hom = fieldSpecMap ℚ F := by
      rw [← Over.w q, ← Category.assoc, hy, Over.w x]
      rfl
    exact ⟨Over.homMk y hw,Over.OverMorphism.ext hy⟩
  have hz : (0 : B₀.pointsOver F) ∈ actionSubImage F i := by
    refine ⟨(1 : Over.mk (fieldSpecMap ℚ F) ⟶ P.variety) ≫ q, ?_⟩
    rw [Category.assoc, MonObj.one_comp] <;> rfl
  have hd : ∀ x ∈ actionSubImage F i, ∀ y ∈ actionSubImage F i, x - y ∈ actionSubImage F i := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    obtain ⟨a,rfl⟩ := lift x
    obtain ⟨b,rfl⟩ := lift y
    refine ⟨(a / b) ≫ q, ?_⟩
    simp only [Category.assoc, div_eq_mul_inv, MonObj.mul_comp, GrpObj.inv_comp, sub_eq_add_neg] <;> rfl
  exact descendSubgroup (K := F) B₀ Z i ci red hz hd

#print axioms sectionTwelveFourGroupN7
end Q484.Curve