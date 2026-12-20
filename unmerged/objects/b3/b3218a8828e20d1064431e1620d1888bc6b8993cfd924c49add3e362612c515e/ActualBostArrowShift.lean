import Q484.HeightFull.ActualBostCotangentLocal

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K}
  {E F : VectorExtension A} {b : Fin F.degree → L}
  {U : Bool → Over (Spec (.of K))} {σ : ∀ j, U j ⟶ Over.mk (fieldSpecMap K L)}
  {r : ∀ j, U j ⟶ E.total} {t : ∀ j, U j ⟶ F.total}
  {T : Over (Spec (.of K))} {s : T ⟶ Over.mk (fieldSpecMap K L)}
  {x : T ⟶ E.total} {y : T ⟶ F.total}

theorem actualBostLocal_shift (h : actualBostLocal b σ r t s x y) (a : Γ(T.left,⊤)) :
    actualBostLocal b σ r t s (x * (E.kernel T (fun _ => a)).toMul)
      (y * (F.kernel T (fun i => a * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b i)))).toMul) := by
  obtain ⟨j,f,z,hf,rfl,rfl⟩ := h
  refine ⟨j,f,z + a,hf,?_,?_⟩
  · rw [mul_assoc]
    exact congrArg (fun w => (f ≫ r j) * Additive.toMul w)
      (map_add (E.kernel T) (fun _ => z) (fun _ => a)).symm
  · rw [mul_assoc]
    apply congrArg (fun w => (f ≫ t j) * Additive.toMul w)
    change F.kernel T (fun i => z * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b i))) +
      F.kernel T (fun i => a * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b i))) = _
    rw [← map_add]
    apply congrArg (F.kernel T)
    funext i
    rw [Pi.add_apply, add_mul]

#print axioms actualBostLocal_shift
private theorem shiftProj (D : VectorExtension A) (u : T ⟶ D.total) (v : Fin D.degree → Γ(T.left,⊤)) :
    (u * (D.kernel T v).toMul) ≫ D.projection = u ≫ D.projection := by
  have hz : D.project T (D.kernel T v) = 0 := (D.exactness T _).mpr ⟨v,rfl⟩
  have eq := map_add (D.project T) (Additive.ofMul u) (D.kernel T v)
  rw [hz,add_zero] at eq
  exact congrArg Additive.toMul eq

theorem actualBostLocal_proj (hr : ∀ j, t j ≫ F.projection = r j ≫ E.projection)
    (h : actualBostLocal b σ r t s x y) : y ≫ F.projection = x ≫ E.projection := by
  obtain ⟨j,f,z,hf,rfl,rfl⟩ := h
  rw [shiftProj,shiftProj,Category.assoc,Category.assoc,hr]

#print axioms actualBostLocal_proj
end Q484.HeightFull

