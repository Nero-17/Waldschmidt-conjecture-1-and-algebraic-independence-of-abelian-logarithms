import Q484.Geometry.Universal
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1800000

theorem vectorNonSplit {K : Type} [Field K] {A : AbelianVariety K}
    (E : VectorExtension A) (univ : E.universal) (d : Fin E.degree)
    (s : A.variety ⟶ E.total) [IsMonHom s] (hs : s ≫ E.projection = 𝟙 A.variety) :
    False := by
  have eq : E.projection ≫ s = 𝟙 E.total := by
    apply (univ E).unique
    · refine ⟨by rw [Category.assoc,hs,Category.comp_id],?_⟩
      intro T x y
      rw [← Category.assoc,E.additive,← Category.assoc,← Category.assoc]
      exact MonObj.mul_comp (x.toMul ≫ E.projection) (y.toMul ≫ E.projection) s
    · refine ⟨Category.id_comp _,?_⟩
      intro T x y
      simp only [Category.comp_id]; rfl
  let T := fieldSource K
  let v : Fin E.degree → Γ(T.left,⊤) := fun _ => (Scheme.ΓSpecIso (.of K)).inv 1
  have he : E.project T (E.kernel T v) = E.project T (E.kernel T 0) := by
    exact ((E.exactness T _).mpr ⟨v,rfl⟩).trans ((E.exactness T _).mpr ⟨0,rfl⟩).symm
  have ee := congrArg (fun x : schemePoints A.variety T => x.toMul ≫ s) he
  change ((E.kernel T v).toMul ≫ E.projection) ≫ s =
    ((E.kernel T 0).toMul ≫ E.projection) ≫ s at ee
  rw [Category.assoc,Category.assoc,eq,Category.comp_id,Category.comp_id] at ee
  have e := congrFun (E.faithful T (Additive.toMul.injective ee)) d
  have e' : (Scheme.ΓSpecIso (.of K)).inv 1 = 0 := e
  have hh := congrArg (fun a => (Scheme.ΓSpecIso (.of K)).hom a) e'
  simpa using hh

#print axioms vectorNonSplit
end Q484.HeightFull


