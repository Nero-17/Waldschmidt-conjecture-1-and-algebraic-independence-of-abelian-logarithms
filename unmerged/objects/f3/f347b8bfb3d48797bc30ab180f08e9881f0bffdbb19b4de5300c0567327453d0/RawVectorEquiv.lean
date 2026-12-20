import Q484.HeightComplex.RawVectorTin
import Q484.AddSection.Vector
namespace Q484.Height.MarkedProjectionData
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection
open scoped CategoryTheory.MonObj Classical
variable {K F I : Type} [Field K] [Field F] [Algebra K F]
    {J : I → Type} {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
    {A : AbelianVariety K} (datum : MarkedProjectionData G A.variety F J)
    {T : ∀ i, J i → Over (Spec (.of K))} [∀ i j, GrpObj (T i j)] [∀ i j, IsCommMonObj (T i j)]
local notation "Src" => schemePoints G (Over.mk (fieldSpecMap K F))
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

noncomputable def rawVectorEquiv (E : VectorExtension A) (deg : E.degree = 1)
    (liftV : I → (G ⟶ E.total)) [∀ i, IsMonHom (liftV i)]
    (liftT : ∀ i j, G ⟶ T i j) [∀ i j, IsMonHom (liftT i j)]
    (hbase : datum.base = fun z i => E.project _ (mapFieldPoints (liftV i) z))
    (hinj : ∀ x y : Src, (∀ i, mapFieldPoints (liftV i) x = mapFieldPoints (liftV i) y) →
      (∀ i j, mapFieldPoints (liftT i j) x = mapFieldPoints (liftT i j) y) → x = y)
    (hsur : ∀ a : I → E.ambientPoints F, (∀ i, E.project _ (a i) = 0) →
      ∃ x : Src, (∀ i, mapFieldPoints (liftV i) x = a i) ∧ ∀ i j, mapFieldPoints (liftT i j) x = 0) :
    datum.rawVectorKernel liftT ≃+ (I → F) := by
  let k : Fin E.degree := ⟨0,by omega⟩
  let p (x : datum.rawVectorKernel liftT) (i : I) :=
    mapFieldPoints (liftV i) x.val
  have spec (x : datum.rawVectorKernel liftT) (i : I) :
      E.ambientKernel F (vectorAt E (p x i) 0) = p x i := by
    have h := x.property.1 i
    rw [hbase] at h
    rw [vectorAt_spec E _ _ (h.trans (map_zero _).symm),sub_zero]
  let f : datum.rawVectorKernel liftT →+ (I → F) := AddMonoidHom.mk'
    (fun x i => vectorAt E (p x i) 0 k) (by
      intro x y
      funext i
      have h : vectorAt E (p (x+y) i) 0 = vectorAt E (p x i) 0 + vectorAt E (p y i) 0 := by
        apply ambientKernel_injective E
        rw [map_add,spec,spec,spec]
        exact map_add (mapFieldPoints (liftV i)) x.val y.val
      exact congrFun h k)
  refine AddEquiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    apply Subtype.ext
    apply hinj
    · intro i
      have he : vectorAt E (p x i) 0 = vectorAt E (p y i) 0 := by
        funext r
        have hr : r = k := Fin.ext (by omega)
        rw [hr]
        exact congrFun h i
      exact (spec x i).symm.trans ((congrArg (E.ambientKernel F) he).trans (spec y i))
    · exact fun i j => (x.property.2 i j).trans (y.property.2 i j).symm
  · intro b
    let a := fun i => E.ambientKernel F (fun _ => b i)
    have ha (i : I) : E.project _ (a i) = 0 := by
      apply (E.exactness _ _).mpr
      exact ⟨fun _ => (Scheme.ΓSpecIso (.of F)).inv (b i),rfl⟩
    obtain ⟨x,hx,ht⟩ := hsur a ha
    have hb (i : I) : datum.base x i = 0 := by
      rw [hbase]
      exact (congrArg (E.project _) (hx i)).trans (ha i)
    let y : datum.rawVectorKernel liftT := ⟨x,hb,ht⟩
    refine ⟨y,?_⟩
    funext i
    exact congrFun (vectorAt_unique E (p y i) 0 (fun _ => b i)
      (by rw [sub_zero]; exact (hx i).symm)) k

#print axioms rawVectorEquiv
end Q484.Height.MarkedProjectionData
