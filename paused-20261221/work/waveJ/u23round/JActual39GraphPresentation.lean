import JActual39Presentation
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped Classical CategoryTheory.MonObj
namespace Q484.Rank
open Q484.Geometry
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def actual39_presented_graph {X U : Scheme.{0}} {T : Over (Spec (.of ℚ))}
    (f : T.left ⟶ X) (u : U ⟶ X) : Prop :=
  actual39_graph f u ∧ actual39_presented (pullback f u) (pullback.fst f u ≫ T.hom)

theorem actual39_present_graph {X U : Scheme.{0}} {T : Over (Spec (.of ℚ))}
    [LocallyOfFiniteType T.hom] {f : T.left ⟶ X} {u : U ⟶ X}
    (h : actual39_graph f u) : actual39_presented_graph (T := T) f u := by
  refine ⟨h,?_⟩
  obtain ⟨ha,ht,_⟩ := h
  exact actual39_present _

theorem actual39_present_operations (A : AbelianVariety ℚ) {m : ℕ} (x : Fin m → A.points) :
    ∃ U : Scheme.OpenCover.{0,0} A.variety.left, Finite U.I₀ ∧
      (∀ i, actual39_presented (U.X i) (U.f i ≫ A.variety.hom)) ∧
      (∀ i j, actual39_presented (pullback (U.f i) (U.f j))
        (pullback.fst (U.f i) (U.f j) ≫ U.f i ≫ A.variety.hom)) ∧
      (∀ i k, actual39_presented_graph (T := fieldSource ℚ) (x k).toMul.left (U.f i)) ∧
      ∀ (T : Over (Spec (.of ℚ))) [IsAffine T.left] [LocallyOfFiniteType T.hom]
        (a b : schemePoints A.variety T) (i : U.I₀),
        actual39_presented_graph (T := T) (a + b).toMul.left (U.f i) ∧
        actual39_presented_graph (T := T) (-a).toMul.left (U.f i) ∧
        actual39_presented_graph (T := T) (0 : schemePoints A.variety T).toMul.left (U.f i) := by
  obtain ⟨U,hU,hc,ho,hx,hg⟩ := actual39_present_atlas A x
  refine ⟨U,hU,hc,ho,?_,?_⟩
  · intro i k
    letI : LocallyOfFiniteType (fieldSource ℚ).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℚ))))
    exact actual39_present_graph (T := fieldSource ℚ) (hx i k)
  · intro T ha ht a b i
    obtain ⟨hp,hn,hz⟩ := hg T a b i
    exact ⟨actual39_present_graph (T := T) hp, actual39_present_graph (T := T) hn,
      actual39_present_graph (T := T) hz⟩
end Q484.Rank
