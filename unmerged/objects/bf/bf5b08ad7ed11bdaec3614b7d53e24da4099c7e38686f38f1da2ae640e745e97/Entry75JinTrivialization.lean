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

variable {L : Type} [Field L] (C : AbelianVariety L)
  {T H : Over (Spec (.of L))} [GrpObj T] [IsCommMonObj T] [IsAffine T.left]
  [GrpObj H] [IsCommMonObj H]
  (i : T ⟶ H) [Mono i] [IsMonHom i] (p : H ⟶ C.variety) [IsMonHom p]
  (ker : ∀ U (f : U ⟶ H), f ≫ p = 1 → ∃ b, b ≫ i = f)

include ker in
theorem entry75JinTrivialRead {A B M : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup M] [Module L M]
    (N : ℕ) (π : B →+ A) (κ : π.ker ≃+ Additive Lˣ)
    (a : A ≃+ schemePoints C.variety (fieldSource L))
    (b : schemePoints H (fieldSource L) ≃+ B)
    (proj : ∀ y, (a (π (b y))).toMul = y.toMul ≫ p)
    (n : C.variety ⟶ C.variety) [IsMonHom n]
    (hn : ∀ x, (a x).toMul ≫ n = (a (N • x)).toMul)
    (E : Over C.variety.left) (zero : C.variety.left ⟶ E.left)
    (j : Over.mk p.left ⟶ E) [IsOpenImmersion j.left]
    (complement : Set.range j.left = (Set.range zero)ᶜ)
    (hz : zero ≫ E.hom = 𝟙 C.variety.left)
    (e : 𝔸(Unit; C.variety.left) ⟶ E.left)
    (sq : IsPullback (𝔸(Unit; C.variety.left) ↘ C.variety.left) e n.left E.hom)
    (hzero : homOfVector (𝟙 C.variety.left) (fun _ : Unit => 0) ≫ e = n.left ≫ zero)
    (v : M) (raw : M → (Spec (.of L) ⟶ E.left))
    (axis : ∀ l : Lˣ, (b.symm (κ.symm (Additive.ofMul l)).val).toMul.left ≫ j.left =
      raw ((l : L) • v))
    (g : A → Lˣ) (coord : killedBy N A → M ≃ₗ[L] L)
    (value : ∀ x, coord x v = (g x.val : L))
    (fibre : ∀ (x : killedBy N A) (m : M), raw m =
      homOfVector (a x.val).toMul.left
        (fun _ : Unit => (Scheme.ΓSpecIso (.of L)).inv (coord x m)) ≫ e) :
    ∃ (u : A →+ B) (h : ∀ x, π (u x) = N • x), ∀ x : killedBy N A,
      (κ ⟨u x.val,by change π (u x.val) = 0; rw [h]; exact x.property⟩).toMul =
        g 0 / g x.val := by
  have spec := entry75JinTrivialization n.left E zero hz e sq hzero
  refine entry75JinTorsorRead C i p ker N π κ a b proj n hn E zero j complement
    (homOfVector (𝟙 C.variety.left) (fun _ : Unit => 1) ≫ e)
    spec.1 spec.2.1 v raw axis g (fun x => (coord x).symm 1) ?_ ?_
  · intro x
    rw [spec.2.2 _ (a x.val).toMul.left,fibre x]
    simp
  · intro x
    apply (coord x).injective
    rw [map_smul,LinearEquiv.apply_symm_apply,smul_eq_mul,mul_one,value]

#print axioms entry75JinTrivialRead
end
end Q484.JointCrystal
