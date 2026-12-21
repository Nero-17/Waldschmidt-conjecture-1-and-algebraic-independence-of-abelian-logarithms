import Q484.Projection.VeroneseGlue
open CategoryTheory AlgebraicGeometry
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Glue a partially defined graph without choosing coordinates globally.
The conclusion also covers maps from nonreduced schemes. -/
theorem picTotalGraph {X G B : Scheme.{0}} (π : G ⟶ B) (b : X ⟶ B)
    (R : ∀ T : Scheme.{0}, (T ⟶ X) → (T ⟶ G) → Prop)
    (nat : ∀ {T U : Scheme.{0}} (f : U ⟶ T) (x : T ⟶ X) (z : T ⟶ G),
      R T x z → R U (f ≫ x) (f ≫ z))
    (uniq : ∀ {T : Scheme.{0}} {x : T ⟶ X} {z w : T ⟶ G}, R T x z → R T x w → z = w)
    (base : ∀ {T : Scheme.{0}} {x : T ⟶ X} {z : T ⟶ G}, R T x z → z ≫ π = x ≫ b)
    (ex : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ z : U.toScheme ⟶ G, R _ U.ι z) :
    ∃ m : X ⟶ G, m ≫ π = b ∧
      ∀ (T : Scheme.{0}) (f : T ⟶ X) (z : T ⟶ G), R T f z → f ≫ m = z := by
  choose U hU z hz using ex
  have cover : iSup U = ⊤ := by
    apply top_unique
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hU x⟩
  obtain ⟨m,hm⟩ := Q484.Projection.Veronese.glue U cover z (by
    intro i j T p q h
    have hi := nat p _ _ (hz i)
    rw [h] at hi
    exact uniq hi (nat q _ _ (hz j)))
  refine ⟨m,?_,?_⟩
  · apply Q484.Projection.Veronese.hom_ext U cover
    intro i
    rw [← Category.assoc,hm,base (hz i)]
  intro T f w hw
  apply Scheme.hom_ext_of_forall
  intro t
  let i := f t
  let V := f ⁻¹ᵁ U i
  refine ⟨V,hU i,?_⟩
  let p := f.resLE (U i) V le_rfl
  have hp : p ≫ (U i).ι = V.ι ≫ f := Scheme.Hom.resLE_comp_ι f le_rfl
  have h := nat p _ _ (hz i)
  rw [hp] at h
  rw [← Category.assoc,← hp,Category.assoc,hm]
  exact uniq h (nat V.ι _ _ hw)

#print axioms picTotalGraph
end Q484.HeightFull
