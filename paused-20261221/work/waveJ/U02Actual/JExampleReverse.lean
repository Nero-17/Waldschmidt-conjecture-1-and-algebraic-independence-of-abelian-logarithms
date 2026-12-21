import JExampleExplicit
namespace Q484.Unnumbered
open MvPolynomial Matrix
theorem example_independent_of_five {K L : Type} [Field K] [Field L] [Algebra K L]
    (u v z w t : L) (c : K)
    (h : RingHom.ker (aeval ![u,v,z,w,t] : MvPolynomial (Fin 5) K →ₐ[K] L) =
      Ideal.span {X 2 - 2 * X 0, X 3 - 2 * X 1 - C c}) :
    AlgebraicIndependent K ![u,v,t] := by
  let i : Fin 3 → Fin 5 := ![0,1,4]
  let r : MvPolynomial (Fin 5) K →ₐ[K] MvPolynomial (Fin 3) K :=
    aeval ![X 0, X 1, 2 * X 0, 2 * X 1 + C c, X 2]
  have back : r.comp (rename i) = AlgHom.id K _ := by
    ext j
    fin_cases j <;> simp [r,i]
  have ev : (aeval ![u,v,z,w,t] : MvPolynomial (Fin 5) K →ₐ[K] L).comp
      (rename i) = aeval ![u,v,t] := by
    ext j
    fin_cases j <;> simp [i]
  have le : RingHom.ker (aeval ![u,v,z,w,t] : MvPolynomial (Fin 5) K →ₐ[K] L) ≤
      RingHom.ker r := by
    rw [h]
    apply Ideal.span_le.mpr
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl <;> simp [RingHom.mem_ker,r,← one_add_one_eq_two] <;> ring
  change Function.Injective (aeval ![u,v,t] : MvPolynomial (Fin 3) K →ₐ[K] L)
  intro f g he
  have hz : rename i (f - g) ∈ RingHom.ker
      (aeval ![u,v,z,w,t] : MvPolynomial (Fin 5) K →ₐ[K] L) := by
    rw [RingHom.mem_ker]
    change ((aeval ![u,v,z,w,t] : MvPolynomial (Fin 5) K →ₐ[K] L).comp (rename i)) (f-g) = 0
    rw [ev,map_sub,he,sub_self]
  have hp := RingHom.mem_ker.mp (le hz)
  change (r.comp (rename i)) (f-g) = 0 at hp
  rw [back] at hp
  exact sub_eq_zero.mp hp
end Q484.Unnumbered
