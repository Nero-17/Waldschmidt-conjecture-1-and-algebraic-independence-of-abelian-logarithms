import Q484.Crystal.ExceptionNeroFirstVeluClassJoint
namespace Q484.Crystal.NeroFirstCopy
open Module
variable {k F E T : Type} [Field k] [Field F] [CharZero F]
    [AddCommGroup E] [Module k E] [AddCommGroup T] [Module k T]
    {K : Type*} [Field K] [CharZero K] [Algebra k K]
theorem firstVeluClassNatural {H : Type*} [Fintype H] [Zero H] [DecidableEq H]
    (D : Derivation k K K) (A B x y a target : K) (u v translated : H → K)
    (ha : a ≠ 0) (da : D a = 0)
    (hx : y^2 = 4*x^3-A*x-B) (dx : D x = y) (dy : D y = 6*x^2-A/2)
    (hu : ∀ i, i ≠ 0 → v i ^ 2 = 4*u i ^ 3-A*u i-B)
    (sep : ∀ i, i ≠ 0 → x ≠ u i)
    (du : ∀ i, i ≠ 0 → D (u i) = 0) (dv : ∀ i, i ≠ 0 → D (v i) = 0)
    (origin : translated 0 = x)
    (add : ∀ i, i ≠ 0 → translated i = ((y-v i)/(2*(x-u i)))^2 - x - u i)
    (trace : target = ((∑ i, translated i) - ∑ i ∈ Finset.univ.erase (0 : H), u i) / a^2)
    (τ : F →+* k) (j : Fin 4) (α S : F)
    (ea : algebraMap k K (τ α) = a)
    (es : algebraMap k K (τ S) = ∑ i ∈ Finset.univ.erase (0 : H), u i)
    (f : Basis (Fin 2) k T) (d : Basis (Fin 2) k E) (qmap : T →ₗ[k] E)
    (cl : K →ₗ[k] E) (kill : ∀ z, cl (D z) = 0)
    (h₀ : cl 1 = d 0) (h₁ : cl (-x) = d 1)
    {M : Type*} [Field M] [Algebra k M] (φ : M →ₐ[k] K)
    (X' : M) (ht : φ X' = target)
    (good : Submodule k M) (one : (1 : M) ∈ good) (negX : -X' ∈ good)
    (clT : good →ₗ[k] T)
    (hf₀ : clT ⟨1,one⟩ = f 0) (hf₁ : clT ⟨-X',negX⟩ = f 1)
    (nat : ∀ g : good, qmap (clT g) = cl (φ g.val * a)) :
    (LinearMap.toMatrix f d qmap).transpose =
      ((firstQuotientScale j : F) • firstVeluMatrixLift j α S (Fintype.card H : F)).map τ :=
 by
  have nat₀ : qmap (f 0) = cl a := by
    rw [← hf₀, nat]
    simp
  have nat₁ : qmap (f 1) = cl (-target * a) := by
    rw [← hf₁, nat]
    simp only [map_neg, ht]
  exact firstVeluClassJoint D A B x y a target u v translated ha da hx dx dy hu sep du dv
    origin add trace τ j α S ea es f d qmap cl kill h₀ h₁ nat₀ nat₁
#print axioms firstVeluClassNatural
end Q484.Crystal.NeroFirstCopy
