import Q484.Unnumbered.EllipticExampleN6
import Q484.Unnumbered.EllipticMixedN6

namespace Q484.Unnumbered
open MvPolynomial Matrix

theorem shiftU2Ideal {K L : Type*} [Field K] [Field L] [Algebra K L]
    (u v z : L) (c : K) (h : AlgebraicIndependent K ![u,v,z]) :
    RingHom.ker (aeval ![u,v,2*u,2*v + algebraMap K L c] :
      MvPolynomial (Fin 4) K →ₐ[K] L) =
      Ideal.span {X 2 - 2 * X 0, X 3 - 2 * X 1 - C c} ∧
    RingHom.ker (aeval ![u,v,2*u,2*v + algebraMap K L c,z] :
      MvPolynomial (Fin 5) K →ₐ[K] L) =
      Ideal.span {X 2 - 2 * X 0, X 3 - 2 * X 1 - C c} := by
  let f : Fin 2 → Fin 3 := ![0,1]
  have hf : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f]
  have e : ![u,v,z] ∘ f = ![u,v] := by
    funext i
    fin_cases i <;> rfl
  have huv := h.comp f hf
  rw [e] at huv
  exact ⟨elliptic_example u v c huv, elliptic_mixed_example u v z c h⟩

end Q484.Unnumbered
