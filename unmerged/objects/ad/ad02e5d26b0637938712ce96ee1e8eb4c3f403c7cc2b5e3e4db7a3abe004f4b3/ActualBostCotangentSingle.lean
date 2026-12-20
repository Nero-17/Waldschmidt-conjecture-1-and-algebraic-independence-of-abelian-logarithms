import Q484.HeightFull.ActualBostCotangentLocal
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

theorem actualBostLocalSingle
    (compat : ∀ (j k : Bool) (a : T ⟶ U j) (c : T ⟶ U k) (z : Γ(T.left,⊤)),
      a ≫ σ j = s → c ≫ σ k = s →
      a ≫ r j = (c ≫ r k) * (E.kernel T (fun _ => z)).toMul →
      a ≫ t j = (c ≫ t k) * (F.kernel T (fun n => z * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b n)))).toMul)
    (x : T ⟶ E.total) (y w : T ⟶ F.total)
    (hy : actualBostLocal b σ r t s x y) (hw : actualBostLocal b σ r t s x w) : y = w := by
  obtain ⟨j,a,z,ha,hx,rfl⟩ := hy
  obtain ⟨k,c,v,hc,hx',rfl⟩ := hw
  have h : a ≫ r j = (c ≫ r k) * (E.kernel T (fun _ => v-z)).toMul := by
    apply mul_right_cancel (b := (E.kernel T (fun _ => z)).toMul)
    rw [← hx,hx',mul_assoc]
    apply congrArg (fun q => (c ≫ r k) * Additive.toMul q)
    change _ = E.kernel T (fun _ => v-z) + E.kernel T (fun _ => z)
    rw [← map_add]
    simp [Pi.add_def]
  rw [compat j k a c (v-z) ha hc h,mul_assoc]
  apply congrArg (fun q => (c ≫ t k) * Additive.toMul q)
  change F.kernel T _ + F.kernel T _ = _
  rw [← map_add]
  apply congrArg (F.kernel T)
  funext n
  simp [sub_mul]

#print axioms actualBostLocalSingle
end Q484.HeightFull
