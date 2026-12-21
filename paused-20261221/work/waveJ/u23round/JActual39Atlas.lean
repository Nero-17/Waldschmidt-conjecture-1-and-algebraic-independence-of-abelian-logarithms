import Q484.Spread.AffineCover
import Q484.Geometry.Abelian
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.Rank
open Q484.Geometry
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def actual39_graph {X T U : Scheme.{0}} (f : T ⟶ X) (u : U ⟶ X) : Prop :=
  IsAffine (pullback f u) ∧ LocallyOfFiniteType (pullback.fst f u) ∧
  ∀ (S : Scheme.{0}) (x : S ⟶ T) (y : S ⟶ U), x ≫ f = y ≫ u →
    ∃! z : S ⟶ pullback f u, z ≫ pullback.fst f u = x ∧ z ≫ pullback.snd f u = y

theorem actual39_graph_affine {X T U : Scheme.{0}} [IsAffine T]
    (f : T ⟶ X) (u : U ⟶ X) [IsOpenImmersion u] [IsAffineHom u] :
    actual39_graph f u := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro S x y h
  refine ⟨pullback.lift x y h, ⟨by simp, by simp⟩, ?_⟩
  intro z hz
  apply pullback.hom_ext
  · simpa using hz.1
  · simpa using hz.2

theorem actual39_atlas (A : AbelianVariety ℚ) {m : ℕ} (x : Fin m → A.points) :
    ∃ U : Scheme.OpenCover.{0,0} A.variety.left, Finite U.I₀ ∧
      (∀ i, IsAffine (U.X i) ∧ LocallyOfFiniteType (U.f i ≫ A.variety.hom)) ∧
      (∀ i j, actual39_graph (U.f i) (U.f j)) ∧
      (∀ i k, actual39_graph (x k).toMul.left (U.f i)) ∧
      ∀ (T : Over (Spec (.of ℚ))) [IsAffine T.left]
        (a b : schemePoints A.variety T) (i : U.I₀),
        actual39_graph (a + b).toMul.left (U.f i) ∧
        actual39_graph (-a).toMul.left (U.f i) ∧
        actual39_graph (0 : schemePoints A.variety T).toMul.left (U.f i) := by
  have : CompactSpace A.variety.left := QuasiCompact.compactSpace_of_compactSpace A.variety.hom
  let U := A.variety.left.affineCover.finiteSubcover
  letI : ∀ i, IsAffine (U.X i) := fun i =>
    Scheme.isAffine_affineCover A.variety.left (A.variety.left.affineCover.idx i.1)
  letI : ∀ i, IsAffineHom (U.f i) := fun i => IsAffineHom.of_comp (U.f i) A.variety.hom
  refine ⟨U,inferInstance,fun i => ⟨inferInstance,inferInstance⟩,
    fun i j => actual39_graph_affine _ _, ?_, ?_⟩
  · intro i k
    have : IsAffine (fieldSource ℚ).left := inferInstanceAs (IsAffine (Spec (.of ℚ)))
    exact actual39_graph_affine _ _
  · intro T hT a b i
    exact ⟨actual39_graph_affine _ _, actual39_graph_affine _ _, actual39_graph_affine _ _⟩
end Q484.Rank
