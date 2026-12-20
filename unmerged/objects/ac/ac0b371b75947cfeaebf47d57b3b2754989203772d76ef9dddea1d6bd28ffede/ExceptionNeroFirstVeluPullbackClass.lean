import Q484.Crystal.ExceptionNeroFirstVeluPullbackForm

namespace Q484.Crystal.NeroFirstCopy

variable {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]

theorem firstVeluPullbackClass {H : Type*} [Fintype H] [Zero H] [DecidableEq H]
    (D : Derivation k K K) (A B x y a target : K) (u v translated : H → K)
    (ha : a ≠ 0) (da : D a = 0)
    (hx : y^2 = 4*x^3-A*x-B) (dx : D x = y) (dy : D y = 6*x^2-A/2)
    (hu : ∀ i, i ≠ 0 → v i ^ 2 = 4*u i ^ 3-A*u i-B)
    (sep : ∀ i, i ≠ 0 → x ≠ u i)
    (du : ∀ i, i ≠ 0 → D (u i) = 0) (dv : ∀ i, i ≠ 0 → D (v i) = 0)
    (origin : translated 0 = x)
    (add : ∀ i, i ≠ 0 → translated i = ((y-v i)/(2*(x-u i)))^2 - x - u i)
    (trace : target = ((∑ i, translated i) - ∑ i ∈ Finset.univ.erase (0 : H), u i) / a^2)
    (α S : k) (ea : algebraMap k K α = a)
    (es : algebraMap k K S = ∑ i ∈ Finset.univ.erase (0 : H), u i)
    {V : Type*} [AddCommGroup V] [Module k V]
    (cl : K →ₗ[k] V) (kill : ∀ z, cl (D z) = 0) :
    cl (-target * a) = (S / α) • cl 1 + ((Fintype.card H : k) / α) • cl (-x) := by
  rw [firstVeluPullbackForm D A B x y a target u v translated ha da hx dx dy hu sep du dv
    origin add trace, map_add, kill, add_zero, map_add, ← map_smul, ← map_smul]
  simp only [Algebra.smul_def, map_div₀, map_natCast, ea, es, mul_one]

theorem firstVeluPullbackCoords {V : Type*} [AddCommGroup V] [Module k V]
    (cl : K →ₗ[k] V) (x t : K) (r s : k)
    (pull : cl t = r • cl 1 + s • cl (-x))
    (basis : Module.Basis (Fin 2) k V)
    (h₀ : cl 1 = basis 0) (h₁ : cl (-x) = basis 1) :
    basis.repr (cl t) 0 = r ∧ basis.repr (cl t) 1 = s := by
  rw [pull, h₀, h₁]
  simp [Finsupp.single_apply]

#print axioms firstVeluPullbackClass
#print axioms firstVeluPullbackCoords
end Q484.Crystal.NeroFirstCopy

