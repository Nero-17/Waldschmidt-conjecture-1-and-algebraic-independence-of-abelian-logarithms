import Q484.HeightFull.ActualBostCotangentAll
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K}
  {E F : VectorExtension A} (b : Fin F.degree → L)
  {U : Bool → Over (Spec (.of K))} (σ : ∀ j, U j ⟶ Over.mk (fieldSpecMap K L))
  (r : ∀ j, U j ⟶ E.total) (t : ∀ j, U j ⟶ F.total)
  {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L))
  (x : T ⟶ E.total) (y : T ⟶ F.total)

def actualBostLocal : Prop :=
  ∃ (j : Bool) (a : T ⟶ U j) (z : Γ(T.left,⊤)), a ≫ σ j = s ∧
    x = (a ≫ r j) * (E.kernel T (fun _ => z)).toMul ∧
    y = (a ≫ t j) * (F.kernel T (fun n => z * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b n)))).toMul

theorem actualBostLocalPull (h : actualBostLocal b σ r t s x y)
    {V : Over (Spec (.of K))} (f : V ⟶ T) :
    actualBostLocal b σ r t (f ≫ s) (f ≫ x) (f ≫ y) := by
  obtain ⟨j,a,z,ha,rfl,rfl⟩ := h
  refine ⟨j, f ≫ a, f.left.appTop z, by rw [Category.assoc, ha], ?_, ?_⟩
  · rw [MonObj.comp_mul,Category.assoc]
    exact congrArg (fun w => (f ≫ a ≫ r j) * Additive.toMul w) (E.natural f (fun _ => z))
  · rw [MonObj.comp_mul,Category.assoc]
    apply congrArg (fun w => (f ≫ a ≫ t j) * Additive.toMul w)
    refine (F.natural f _).trans ?_
    apply congrArg (F.kernel V)
    funext n
    change f.left.appTop (z * _) = _ * (f.left ≫ s.left).appTop _
    rw [map_mul,Scheme.Hom.comp_appTop,CommRingCat.comp_apply]

#print axioms actualBostLocalPull
end Q484.HeightFull
