import Q484.HeightFull.VectorOpenSquare
import Q484.Geometry.TorsorDifference
import Q484.Geometry.TorsorLocal
namespace Q484.HeightFull.Fiber
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    (L : ∀ T : Over (Spec (.of K)), (Fin E.degree → Γ(T.left,⊤)) →+ (Fin E.degree → Γ(T.left,⊤)))
    (nat : ∀ {T S : Over (Spec (.of K))} (f : S ⟶ T) (v : Fin E.degree → Γ(T.left,⊤)),
      L S (fun i => f.left.appTop (v i)) = fun i => f.left.appTop (L T v i))

variable {T S B : Over (Spec (.of K))}

theorem lift (f : T ⟶ B) (U : B.left.Opens) (h : ∀ x, f.left x ∈ U) :
    ∃ a : T ⟶ openSource B U, a ≫ openArrow B U = f := by
  have hr : Set.range f.left ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨x,rfl⟩
    exact h x
  let a := IsOpenImmersion.lift U.ι f.left hr
  have ha : a ≫ U.ι = f.left := IsOpenImmersion.lift_fac _ _ _
  exact ⟨Over.homMk a (by change a ≫ U.ι ≫ B.hom = T.hom; rw [← Category.assoc,ha,Over.w]),Over.OverMorphism.ext ha⟩

theorem ext (U V : T.left.Opens) (cover : U ⊔ V = ⊤) (f g : T ⟶ B)
    (hu : openArrow T U ≫ f = openArrow T U ≫ g)
    (hv : openArrow T V ≫ f = openArrow T V ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  have e := Q484.Crystal.twoOpenGlue U V cover (U.ι ≫ g.left) (V.ι ≫ g.left)
    (by rw [← Category.assoc,← Category.assoc,Scheme.homOfLE_ι,Scheme.homOfLE_ι])
  exact e.unique ⟨congrArg (fun z => z.left) hu,congrArg (fun z => z.left) hv⟩ ⟨rfl,rfl⟩

theorem coverLift (f : T ⟶ B) (U : B.left.Opens) :
    ∃ a : openSource T (f.left ⁻¹ᵁ U) ⟶ openSource B U,
      a ≫ openArrow B U = openArrow T (f.left ⁻¹ᵁ U) ≫ f := by
  apply lift
  intro x
  exact x.property

include nat in
theorem localMap (p : B ⟶ A.variety) (t : schemePoints E.total B)
    (ht : t.toMul ≫ E.projection = p)
    (a : T ⟶ B) (x : T ⟶ E.total) (hx : x ≫ E.projection = a ≫ p) :
    ∃ F : T ⟶ E.total, F ≫ E.projection = x ≫ E.projection ∧
      ∀ {S : Over (Spec (.of K))} (q : S ⟶ T),
        ∃ v, E.kernel S v = Additive.ofMul (q ≫ x) - restrictPoints E.total (q ≫ a) t ∧
        Additive.ofMul (q ≫ F) = restrictPoints E.total (q ≫ a) t + E.kernel S (L S v) := by
  have he : x ≫ E.projection = (a ≫ t.toMul) ≫ E.projection := by rw [Category.assoc,ht,hx]
  let v := E.torsorDifference x (a ≫ t.toMul) he
  let y := restrictPoints E.total a t
  refine ⟨(y + E.kernel T (L T v)).toMul,?_,?_⟩
  · apply Additive.ofMul.injective
    change E.project T (y + E.kernel T (L T v)) = _
    have hz : E.project T (E.kernel T (L T v)) = 0 :=
      (E.exactness _ _).mpr ⟨_,rfl⟩
    rw [map_add,hz,add_zero,he]
    rfl
  · intro S q
    have eq : restrictPoints E.total q y = restrictPoints E.total (q ≫ a) t :=
      congrArg Additive.ofMul (Category.assoc q a t.toMul).symm
    refine ⟨fun i => q.left.appTop (v i),?_,?_⟩
    · rw [← E.natural q v,← eq]
      have hv : E.kernel T v = Additive.ofMul x - y := E.torsorDifference_spec _ _ _
      rw [hv,map_sub]
      rfl
    · change restrictPoints E.total q (y + E.kernel T (L T v)) = _
      rw [map_add,eq,E.natural,nat q v]

end Q484.HeightFull.Fiber
