import Q484.HeightFull.ActualBostArrowLinearGlue
import Q484.HeightFull.ActualBostArrowAdd
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} {E F : VectorExtension A}

variable (P : ∀ {T : Over (Spec (.of K))}, (T ⟶ Over.mk (fieldSpecMap K L)) →
    (T ⟶ E.total) → (T ⟶ F.total) → Prop)
    (pull : ∀ {T U : Over (Spec (.of K))} {s x y}, P (T := T) s x y →
      ∀ a : U ⟶ T, P (a ≫ s) (a ≫ x) (a ≫ y))
    (unique : ∀ {T : Over (Spec (.of K))} {s x y y'}, P (T := T) s x y → P s x y' → y = y')
    (cover : ∀ (T : Over (Spec (.of K))) (s : T ⟶ Over.mk (fieldSpecMap K L)) (x : T ⟶ E.total),
      ∃ V : T.left.OpenCover.{0}, ∀ i : V.I₀, ∃ y, P (actualBostInc V i ≫ s) (actualBostInc V i ≫ x) y)

include pull unique cover in
theorem actualBostGlueTranslate (b : Fin F.degree → L)
    (proj : ∀ {T : Over (Spec (.of K))} {s x y}, P (T := T) s x y → y ≫ F.projection = x ≫ E.projection)
    (shift : ∀ {T : Over (Spec (.of K))} {s x y}, P (T := T) s x y → ∀ a : Γ(T.left,⊤),
      P s (x * (E.kernel T (fun _ => a)).toMul)
        (y * (F.kernel T (fun i => a * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b i)))).toMul)) :
    Nonempty (ActualBostTranslation E F b) := by
  choose f hf using actualBostGlueLocal P pull unique cover
  refine ⟨{ app := fun {T} s x => f T s x
            natural := ?_
            proj := ?_
            shift := ?_ }⟩
  · intro T U a s x
    obtain ⟨V,hV⟩ := cover U (a ≫ s) (a ≫ x)
    apply Over.OverMorphism.ext
    apply V.hom_ext
    intro i
    obtain ⟨y,hy⟩ := hV i
    let j := actualBostInc V i
    have h : j ≫ a ≫ f T s x = j ≫ f U (a ≫ s) (a ≫ x) := by
      rw [hf U _ _ j y hy,← Category.assoc]
      apply hf T s x (j ≫ a) y
      rw [Category.assoc,Category.assoc]
      exact hy
    exact congrArg (fun m => m.left) h
  · intro T s x
    obtain ⟨V,hV⟩ := cover T s x
    apply Over.OverMorphism.ext
    apply V.hom_ext
    intro i
    obtain ⟨y,hy⟩ := hV i
    let j := actualBostInc V i
    have h : j ≫ f T s x ≫ F.projection = j ≫ x ≫ E.projection := by
      rw [← Category.assoc,hf T _ _ j y hy,proj hy,Category.assoc]
    exact congrArg (fun m => m.left) h
  · intro T s x a
    obtain ⟨V,hV⟩ := cover T s x
    apply Over.OverMorphism.ext
    apply V.hom_ext
    intro i
    obtain ⟨y,hy⟩ := hV i
    let j := actualBostInc V i
    have aux {D : VectorExtension A} (v : Fin D.degree → Γ(T.left,⊤)) :
        j ≫ (D.kernel T v).toMul = (D.kernel _ (fun l => j.left.appTop (v l))).toMul :=
      congrArg Additive.toMul (D.natural j v)
    have h : j ≫ f T s (x * (E.kernel T (fun _ => a)).toMul) =
        j ≫ (f T s x * (F.kernel T (fun l => a * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b l)))).toMul) := by
      rw [MonObj.comp_mul,hf T _ _ j y hy,aux]
      apply hf
      rw [MonObj.comp_mul,aux]
      simpa only [map_mul,Over.comp_left,Scheme.Hom.comp_appTop,CommRingCat.comp_apply] using
        shift hy (j.left.appTop a)
    exact congrArg (fun m => m.left) h
#print axioms actualBostGlueTranslate
end Q484.HeightFull
