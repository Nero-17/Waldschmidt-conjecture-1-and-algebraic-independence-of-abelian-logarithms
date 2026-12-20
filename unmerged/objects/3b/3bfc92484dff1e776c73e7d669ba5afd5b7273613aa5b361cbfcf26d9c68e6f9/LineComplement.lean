import Q484.HeightFull.LineSections

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Height
open AffineSpace

variable {T : Scheme.{0}}

theorem affineLine_one_ne_zero (x : T) :
    homOfVector (𝟙 T) (fun _ : Unit => 1) x ≠
      homOfVector (𝟙 T) (fun _ : Unit => 0) x := by
  let U := (𝔸(Unit; T)).basicOpen (coord T ())
  have h : homOfVector (𝟙 T) (fun _ : Unit => 1) x ∈ U := by
    change x ∈ homOfVector (𝟙 T) (fun _ : Unit => 1) ⁻¹ᵁ U
    unfold U
    rw [Scheme.preimage_basicOpen_top,homOfVector_appTop_coord,Scheme.basicOpen_one]
    trivial
  intro he
  rw [he] at h
  change x ∈ homOfVector (𝟙 T) (fun _ : Unit => 0) ⁻¹ᵁ U at h
  unfold U at h
  rw [Scheme.preimage_basicOpen_top,homOfVector_appTop_coord,Scheme.basicOpen_zero] at h
  exact h

/-- Local affine-line coordinates respecting the zero section. -/
def LineChart (E : Over T) (zero : T ⟶ E.left) (U : T.Opens) : Prop :=
  ∃ e : 𝔸(Unit; U.toScheme) ⟶ E.left, IsOpenImmersion e ∧
    e ≫ E.hom = (𝔸(Unit; U.toScheme) ↘ U.toScheme) ≫ U.ι ∧
    homOfVector (𝟙 U.toScheme) (fun _ : Unit => 0) ≫ e = U.ι ≫ zero

theorem LineChart.punctured_section {E L : Over T} {zero : T ⟶ E.left}
    (hz : zero ≫ E.hom = 𝟙 T) (i : L ⟶ E) [IsOpenImmersion i.left]
    (complement : Set.range i.left = (Set.range zero)ᶜ)
    {U : T.Opens} (chart : LineChart E zero U) :
    ∃ s : U.toScheme ⟶ L.left, s ≫ L.hom = U.ι := by
  obtain ⟨e,hi,he,hzero⟩ := chart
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
  refine ⟨IsOpenImmersion.lift i.left t hr, ?_⟩
  rw [← Over.w i,← Category.assoc,IsOpenImmersion.lift_fac,ht]

variable {J : Type} [Finite J] {S : Scheme.{0}} {X Z : Over S}

theorem line_complement_product_sections (π : X ⟶ Z)
    (E L : J → Over Z.left) (zero : ∀ j, Z.left ⟶ (E j).left)
    (hz : ∀ j, zero j ≫ (E j).hom = 𝟙 Z.left)
    (i : ∀ j, L j ⟶ E j) [∀ j, IsOpenImmersion (i j).left]
    (complement : ∀ j, Set.range (i j).left = (Set.range (zero j))ᶜ)
    (pr : ∀ j, Over.mk π.left ⟶ L j)
    (fan : IsLimit (Fan.mk (f := L) (Over.mk π.left) pr))
    (charts : ∀ j, ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧ LineChart (E j) (zero j) U) :
    ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ X.left, s ≫ π.left = U.ι := by
  apply finite_product_local_sections L (Over.mk π.left) pr fan
  intro j y
  obtain ⟨U,hu,h⟩ := charts j y
  exact ⟨U,hu,h.punctured_section (hz j) (i j) (complement j)⟩

end Q484.Height
