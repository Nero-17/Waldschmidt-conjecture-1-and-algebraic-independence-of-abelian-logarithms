import Mathlib.AlgebraicGeometry.Gluing

open CategoryTheory AlgebraicGeometry
namespace Q484.AddChange
universe u v

theorem JSHeightGlue_inversion {X Y : Scheme.{u}}
    (𝒰 : Scheme.OpenCover.{v} X)
    (inv : X ⟶ X) (e : X ⟶ Y) (transpose : Y ⟶ Y)
    (V : 𝒰.I₀ → Y.Opens)
    (a b : ∀ i, 𝒰.X i ⟶ (V i).toScheme)
    (ha : ∀ i, (𝒰.f i ≫ inv) ≫ e = a i ≫ (V i).ι)
    (hb : ∀ i, (𝒰.f i ≫ e) ≫ transpose = b i ≫ (V i).ι)
    (hab : ∀ i, a i = b i) :
    inv ≫ e = e ≫ transpose := by
  apply 𝒰.hom_ext
  intro i
  rw [← Category.assoc, ha i, ← Category.assoc, hb i, hab i]

end Q484.AddChange
