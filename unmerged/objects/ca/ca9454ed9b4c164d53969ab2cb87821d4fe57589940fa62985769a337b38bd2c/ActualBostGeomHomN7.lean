import Q484.HeightFull.ActualBostGeneratorN7
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} {B : AbelianVariety L}
  (U : VectorExtension B)

abbrev actualBostTestN7 {T : Over (Spec (.of K))}
    (s : T ⟶ Over.mk (fieldSpecMap K L)) : Over (Spec (.of L)) := Over.mk s.left

def actualBostRestrictN7 {T R : Over (Spec (.of K))}
    (a : R ⟶ T) (s : T ⟶ Over.mk (fieldSpecMap K L)) :
    actualBostTestN7 (a ≫ s) ⟶ actualBostTestN7 s := Over.homMk a.left rfl

variable (base : ∀ {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L)),
    (actualBostTestN7 s ⟶ B.variety) →* (T ⟶ A.variety))

structure ActualBostGeomHomN7 (F : VectorExtension A) where
  app : ∀ {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L)),
    (actualBostTestN7 s ⟶ U.total) → (T ⟶ F.total)
  natural : ∀ {T R : Over (Spec (.of K))} (a : R ⟶ T) (s : T ⟶ Over.mk (fieldSpecMap K L))
    (x : actualBostTestN7 s ⟶ U.total), a ≫ app s x = app (a ≫ s) (actualBostRestrictN7 a s ≫ x)
  mul : ∀ {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L))
    (x y : actualBostTestN7 s ⟶ U.total), app s (x*y) = app s x * app s y
  proj : ∀ {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L))
    (x : actualBostTestN7 s ⟶ U.total), app s x ≫ F.projection = base s (x ≫ U.projection)

variable {U base} {E F : VectorExtension A}
def actualBostGeomPostN7 (q : ActualBostGeomHomN7 U (@base) E) (f : ActualArrowOver E F L) :
    ActualBostGeomHomN7 U (@base) F where
  app s x := f.app s (q.app s x)
  natural a s x := by rw [f.natural,q.natural]
  mul s x y := by rw [q.mul,f.mul]
  proj s x := by rw [f.proj,q.proj]

def actualBostGeomEvalN7 (q : ActualBostGeomHomN7 U (@base) F) :
    Over.mk (fieldSpecMap K L) ⟶ F.total :=
  q.app (𝟙 _) (U.kernel _ (fun _ => 1)).toMul

theorem actualBostGeomCoordsN7 (q : ActualBostGeomHomN7 U (@base) F) :
    ∃ d : Fin F.degree → L, F.kernel (Over.mk (fieldSpecMap K L))
      (fun j => (Scheme.ΓSpecIso (.of L)).inv (d j)) = Additive.ofMul (actualBostGeomEvalN7 q) := by
  let T := Over.mk (fieldSpecMap K L)
  let R := actualBostTestN7 (𝟙 T)
  have hu : (U.kernel R (fun _ => 1)).toMul ≫ U.projection = 1 := by
    have h := (U.exactness R (U.kernel R (fun _ => 1))).mpr ⟨_,rfl⟩
    exact congrArg Additive.toMul h
  have hm : Additive.ofMul (actualBostGeomEvalN7 q) ∈ (F.kernel T).range := by
    apply (F.exactness T _).mp
    change Additive.ofMul (q.app (𝟙 T) (U.kernel R (fun _ => 1)).toMul ≫ F.projection) = 0
    rw [q.proj,hu,map_one]
    rfl
  obtain ⟨v,hv⟩ := hm
  refine ⟨fun j => (Scheme.ΓSpecIso (.of L)).hom (v j),?_⟩
  refine Eq.trans ?_ hv
  apply congrArg (F.kernel T)
  funext j
  rw [← CommRingCat.comp_apply,Iso.hom_inv_id] <;> rfl

def actualBostGeomValueN7 (q : ActualBostGeomHomN7 U (@base) F) : Fin F.degree → L :=
  Classical.choose (actualBostGeomCoordsN7 q)

#print axioms actualBostGeomCoordsN7
end
end Q484.HeightFull



