import Q484.JointCrystal.Entry75JinTorsorRead
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height AffineSpace
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section

theorem entry75JinTrivialization {X Y : Scheme.{0}} (n : X ⟶ Y)
    (E : Over Y) (zero : Y ⟶ E.left) (hz : zero ≫ E.hom = 𝟙 Y)
    (e : 𝔸(Unit; X) ⟶ E.left)
    (sq : IsPullback (𝔸(Unit; X) ↘ X) e n E.hom)
    (hzero : homOfVector (𝟙 X) (fun _ : Unit => 0) ≫ e = n ≫ zero) :
    let t := homOfVector (𝟙 X) (fun _ : Unit => 1) ≫ e
    t ≫ E.hom = n ∧ (∀ x, t x ∉ Set.range zero) ∧
      ∀ (U : Scheme.{0}) (a : U ⟶ X), a ≫ t = homOfVector a (fun _ : Unit => 1) ≫ e := by
  intro t
  have ht : t ≫ E.hom = n := by
    unfold t
    rw [Category.assoc,← sq.w,← Category.assoc,homOfVector_over,Category.id_comp]
  refine ⟨ht,?_,?_⟩
  · rintro x ⟨y,hy⟩
    let r := X.fromSpecResidueField x
    have fixed : E.left.fromSpecResidueField (t x) ≫ E.hom ≫ zero =
        E.left.fromSpecResidueField (t x) := by
      rw [← hy]
      have hmono : Mono (zero.residueFieldMap y) :=
        ConcreteCategory.mono_of_injective _ (zero.residueFieldMap y).hom.injective
      apply (cancel_epi (Spec.map (zero.residueFieldMap y))).mp
      rw [← Category.assoc,zero.SpecMap_residueFieldMap_fromSpecResidueField y,
        Category.assoc,← Category.assoc zero E.hom zero,hz,Category.id_comp]
    have he : r ≫ t = r ≫ n ≫ zero := by
      unfold r
      rw [← ht,Category.assoc,← Category.assoc (X.fromSpecResidueField x) t,
        ← t.SpecMap_residueFieldMap_fromSpecResidueField x,Category.assoc,fixed]
    have eq : r ≫ homOfVector (𝟙 X) (fun _ : Unit => 1) =
        r ≫ homOfVector (𝟙 X) (fun _ : Unit => 0) := by
      apply sq.hom_ext
      · rw [Category.assoc,Category.assoc,homOfVector_over,homOfVector_over]
      · rw [Category.assoc,Category.assoc,hzero]; exact he
    apply affineLine_one_ne_zero x
    have hh := congrArg (fun f : Spec (X.residueField x) ⟶ 𝔸(Unit; X) =>
      f (⊥ : PrimeSpectrum (X.residueField x))) eq
    simpa [r] using hh
  · intro U a
    unfold t
    rw [← Category.assoc,comp_homOfVector,Category.comp_id]
    simp only [Function.comp_def,map_one]

#print axioms entry75JinTrivialization
end
end Q484.JointCrystal
