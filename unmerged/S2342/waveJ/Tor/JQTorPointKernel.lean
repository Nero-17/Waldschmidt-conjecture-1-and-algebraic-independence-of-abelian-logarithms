import JPTorPoints
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
variable {K L : Type} [Field K] [Field L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (N : ℕ)
theorem fwPointKernel_val_injective :
    Function.Injective (fun x : fwPointKernel A s N => x.val) :=
  fun _ _ h => Subtype.ext h
@[simp] theorem fwPointKernel_val_pow (x : fwPointKernel A s N) :
    x.val ^ N = 1 := x.property
theorem fwPointKernel_tuple_injective (k : ℕ) :
    Function.Injective
      (fun u : Fin k → fwPointKernel A s N => fun i => (u i).val) := by
  intro u v h
  funext i
  exact fwPointKernel_val_injective A s N (congrFun h i)
theorem fwPointKernel_translate_pow (k : ℕ)
    (u : Fin k → fwPointKernel A s N)
    (b : Fin k → (Over.mk s ⟶ A.variety)) (i : Fin k) :
    ((u i).val * b i) ^ N = b i ^ N := by
  rw [mul_pow, fwPointKernel_val_pow, one_mul]
end Q484.Local
