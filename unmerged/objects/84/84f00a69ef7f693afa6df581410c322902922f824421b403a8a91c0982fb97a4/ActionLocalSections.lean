import Q484.HeightFull.GoodLineZero
open CategoryTheory AlgebraicGeometry
namespace Q484.Height
open AffineSpace
variable {T : Scheme.{0}} {B S : Over T} (f : S ⟶ B)
    {E : Over B.left} {zero : B.left ⟶ E.left}
    (i : Over.mk f.left ⟶ E) [IsOpenImmersion i.left]
    (complement : Set.range i.left = (Set.range zero)ᶜ)
    (charts : ∀ y : B.left, ∃ U : B.left.Opens, y ∈ U ∧ LineChart E zero U)

include complement charts in
theorem action_local_sections :
    ∀ y : B.left, ∃ U : B.left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ S.left, s ≫ f.left = U.ι := by
  intro y
  obtain ⟨U,hy,h⟩ := charts y
  exact ⟨U,hy,h.punctured_section (lineChart_zero_section charts) i complement⟩

-- The section whose coordinate in the chosen trivialization is one.
include complement charts in
theorem action_local_unit {U : B.left.Opens}
    (e : 𝔸(Unit; U.toScheme) ⟶ E.left) [IsOpenImmersion e]
    (he : e ≫ E.hom = (𝔸(Unit; U.toScheme) ↘ U.toScheme) ≫ U.ι)
    (hzero : homOfVector (𝟙 U.toScheme) (fun _ : Unit => 0) ≫ e = U.ι ≫ zero) :
    ∃! s : U.toScheme ⟶ S.left,
      s ≫ f.left = U.ι ∧
      s ≫ i.left = homOfVector (𝟙 U.toScheme) (fun _ : Unit => 1) ≫ e := by
  have hz := lineChart_zero_section charts
  let t := homOfVector (𝟙 U.toScheme) (fun _ : Unit => 1) ≫ e
  have ht : t ≫ E.hom = U.ι := by
    unfold t
    rw [Category.assoc,he,← Category.assoc,homOfVector_over,Category.id_comp]
  have hr : Set.range t ⊆ Set.range i.left := by
    rw [complement]
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    have hy' : y = U.ι x := by
      calc
        y = (zero ≫ E.hom) y := by rw [hz]; rfl
        _ = (t ≫ E.hom) x := congrArg E.hom hy
        _ = U.ι x := by rw [ht]
    subst y
    apply affineLine_one_ne_zero x
    apply e.isOpenEmbedding.injective
    exact hy.symm.trans (congrArg (fun f : U.toScheme ⟶ E.left => f x) hzero.symm)
  have hw : i.left ≫ E.hom = f.left := Over.w i
  refine ⟨IsOpenImmersion.lift i.left t hr, ⟨?_, IsOpenImmersion.lift_fac _ _ _⟩, ?_⟩
  · refine (congrArg (fun g : S.left ⟶ B.left => IsOpenImmersion.lift i.left t hr ≫ g) hw.symm).trans ?_
    rw [← Category.assoc,IsOpenImmersion.lift_fac,ht]
  · intro s hs
    apply (cancel_mono i.left).mp
    rw [IsOpenImmersion.lift_fac]
    exact hs.2

include complement charts in
theorem action_local_over_unit {U : B.left.Opens}
    (e : 𝔸(Unit; U.toScheme) ⟶ E.left) [IsOpenImmersion e]
    (he : e ≫ E.hom = (𝔸(Unit; U.toScheme) ↘ U.toScheme) ≫ U.ι)
    (hzero : homOfVector (𝟙 U.toScheme) (fun _ : Unit => 0) ≫ e = U.ι ≫ zero) :
    ∃! s : Over.mk (U.ι ≫ B.hom) ⟶ S,
      s ≫ f = Over.homMk U.ι (by rfl) ∧
      s.left ≫ i.left = homOfVector (𝟙 U.toScheme) (fun _ : Unit => 1) ≫ e := by
  obtain ⟨s,⟨h,k⟩,uniq⟩ := action_local_unit f i complement charts e he hzero
  have hw : s ≫ S.hom = U.ι ≫ B.hom := by
    rw [← Over.w f, ← Category.assoc,h]
  refine ⟨Over.homMk s hw, ⟨Over.OverMorphism.ext h, k⟩, ?_⟩
  intro u hu
  exact Over.OverMorphism.ext (uniq u.left ⟨congrArg (fun a => a.left) hu.1, hu.2⟩)

#print axioms action_local_over_unit
#print axioms action_local_sections
#print axioms action_local_unit
end Q484.Height


