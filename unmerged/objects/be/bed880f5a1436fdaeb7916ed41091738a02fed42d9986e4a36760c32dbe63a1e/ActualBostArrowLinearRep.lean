import Q484.HeightFull.ActualBostArrowLinear
import Q484.Geometry.LineSections
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Polynomial Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} {E F : VectorExtension A}

theorem actualBostArrowLinearRep (u : ActualArrowOver E F L) :
    ∃ p : Fin F.degree → L[X], ∀ c : L,
      F.kernel (Over.mk (fieldSpecMap K L)) (fun i => (Scheme.ΓSpecIso (.of L)).inv ((p i).eval c)) =
        Additive.ofMul (u.app (𝟙 _) (E.kernel (Over.mk (fieldSpecMap K L))
          (fun _ => (Scheme.ΓSpecIso (.of L)).inv c)).toMul) := by
  let T := Over.mk (fieldSpecMap K L)
  let U := Over.mk ((lineSource L).hom ≫ fieldSpecMap K L)
  let s : U ⟶ T := Over.homMk (lineSource L).hom rfl
  let v : Fin E.degree → Γ(U.left,⊤) := fun _ => (Scheme.ΓSpecIso (.of L[X])).inv X
  have mem : Additive.ofMul (u.app s (E.kernel U v).toMul) ∈ (F.kernel U).range := by
    apply (F.exactness U _).mp
    change Additive.ofMul (u.app s (E.kernel U v).toMul ≫ F.projection) = 0
    rw [u.proj]
    exact (E.exactness U _).mpr ⟨v,rfl⟩
  obtain ⟨w,hw⟩ := mem
  refine ⟨fun i => (Scheme.ΓSpecIso (.of L[X])).hom (w i), ?_⟩
  intro c
  let a : T ⟶ U := Over.homMk (linePoint c).left (by
    change (linePoint c).left ≫ (lineSource L).hom ≫ fieldSpecMap K L = fieldSpecMap K L
    rw [← Category.assoc, Over.w]
    exact Category.id_comp _)
  have ha : a ≫ s = 𝟙 T := Over.OverMorphism.ext (Over.w (linePoint c))
  have hv : (fun i => a.left.appTop (v i)) =
      (fun _ : Fin E.degree => (Scheme.ΓSpecIso (.of L)).inv c) := by
    funext i
    exact (linePoint_appTop_inv c X).trans (by rw [eval_X])
  have hw' : (fun i => a.left.appTop (w i)) =
      (fun i => (Scheme.ΓSpecIso (.of L)).inv (eval c ((Scheme.ΓSpecIso (.of L[X])).hom (w i)))) := by
    funext i
    rw [← linePoint_appTop_section c (w i)]
    exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of L)).hom_inv_id _).symm
  have h := F.natural a w
  rw [hw,hw'] at h
  refine h.symm.trans ?_
  change Additive.ofMul (a ≫ u.app s (E.kernel U v).toMul) = _
  rw [u.natural,ha]
  have h' := E.natural a v
  rw [hv] at h'
  exact congrArg (fun z : schemePoints E.total T => Additive.ofMul (u.app (𝟙 T) z.toMul)) h'

#print axioms actualBostArrowLinearRep
end Q484.HeightFull
