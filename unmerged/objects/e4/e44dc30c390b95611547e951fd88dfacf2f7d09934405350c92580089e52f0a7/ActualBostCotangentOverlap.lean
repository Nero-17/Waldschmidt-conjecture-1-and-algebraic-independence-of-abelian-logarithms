import Q484.HeightFull.ActualBostCotangentGlue
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K}
  (F : VectorExtension A) (b : Fin F.degree → L)
  {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L))

theorem actualBostCotangentOverlap (r t : T ⟶ F.total)
    (z : Γ(T.left,⊤)) (d h k : Fin F.degree → Γ(T.left,⊤))
    (rt : r = t * (F.kernel T d).toMul)
    (glue : ∀ a : Γ(T.left,⊤),
      d + (h + fun i => a * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b i))) =
      k + fun i => (z+a) * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b i))) :
    r * (F.kernel T h).toMul = (t * (F.kernel T k).toMul) *
      (F.kernel T (fun i => z * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b i)))).toMul := by
  have e : d + h = k + fun i => z * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b i)) := by
    have g := glue 0
    simp only [zero_mul,add_zero] at g
    rw [show (fun _ : Fin F.degree => (0 : Γ(T.left,⊤))) = 0 from rfl,add_zero] at g
    exact g
  have eq := congrArg (F.kernel T) e
  rw [map_add,map_add] at eq
  rw [rt,mul_assoc,mul_assoc]
  exact congrArg (fun a => t * Additive.toMul a) eq

#print axioms actualBostCotangentOverlap
end Q484.HeightFull

