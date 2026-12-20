import Q484.HeightFull.ActionCartierTransition
namespace Q484.HeightFull

variable {A B C : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C]

theorem actionMilnePos (pair : A →ₗ[ℂ] B →ₗ[ℂ] C) (f : C ≃ₗ[ℂ] ℂ)
    (old new : A) (b : B) (p : ℂ) (change : old = p • new) :
    f (pair old b) = f (pair new b) * p := by
  rw [change, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, mul_comm]

theorem actionMilneNeg (pair : A →ₗ[ℂ] B →ₗ[ℂ] C) (f : C ≃ₗ[ℂ] ℂ)
    (a : A) (old new : B) (r : ℂ) (change : new = r • old) :
    f (pair a old) * r = f (pair a new) := by
  rw [change, map_smul, map_smul, smul_eq_mul, mul_comm]

theorem actionMilnePosEval (pair : A →ₗ[ℂ] B →ₗ[ℂ] C) (f : C ≃ₗ[ℂ] ℂ)
    (old new : A) (b : B) (p : ℂ) (change : old = p • new)
    {u v : C} (hu : u = pair old b) (hv : v = pair new b) :
    f u = f v * p := by
  rw [hu, hv, actionMilnePos pair f old new b p change]

theorem actionMilneNegEval (pair : A →ₗ[ℂ] B →ₗ[ℂ] C) (f : C ≃ₗ[ℂ] ℂ)
    (a : A) (old new : B) (r : ℂ) (change : new = r • old)
    {u w : C} (hu : u = pair a old) (hw : w = pair a new) :
    f u * r = f w := by
  rw [hu, hw, actionMilneNeg pair f a old new r change]

#print axioms actionMilnePos
#print axioms actionMilneNeg
#print axioms actionMilnePosEval
#print axioms actionMilneNegEval
end Q484.HeightFull
