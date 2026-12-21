import Q484.Crystal.ExceptionDeuringRealInfinityRepN7
import Q484.Crystal.TraceInfinitySurj

namespace Q484.Crystal.NeroFirstCopy
open MvPolynomial

theorem firstDeuringRealInfExistsN7 {R : Type*} [CommRing R]
    (W : WeierstrassCurve.Affine R) (a : pdInfinityRing W) :
    ∃ p : MvPolynomial (Fin 2) R,
      eval₂Hom (algebraMap R (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] p = a := by
  let f : MvPolynomial (Fin 2) R →ₐ[R] pdInfinityRing W :=
    MvPolynomial.aeval ![traceFrobT W,traceFrobZ W]
  have gen : Algebra.adjoin R ({traceFrobT W,traceFrobZ W} : Set (pdInfinityRing W)) = ⊤ :=
    (trace_infinity_surj W (AlgHom.id R (pdInfinityRing W)) (fun x => ⟨x,rfl⟩)).1
  have le : Algebra.adjoin R ({traceFrobT W,traceFrobZ W} : Set (pdInfinityRing W)) ≤ f.range := by
    apply Algebra.adjoin_le
    intro x hx
    rcases (show x = traceFrobT W ∨ x = traceFrobZ W from hx) with rfl | rfl
    · exact ⟨MvPolynomial.X 0, MvPolynomial.aeval_X _ _⟩
    · exact ⟨MvPolynomial.X 1, MvPolynomial.aeval_X _ _⟩
  rw [gen] at le
  have ha : a ∈ (⊤ : Subalgebra R (pdInfinityRing W)) := by simp
  obtain ⟨p,hp⟩ := show a ∈ f.range from le ha
  exact ⟨p,hp⟩

theorem firstDeuringRealInfReadExistsN7 {R V L : Type*}
    [CommRing R] [CommRing V] [CommRing L] [Algebra R V] [Algebra R L]
    (W : WeierstrassCurve.Affine R) [Algebra (pdInfinityRing W) V]
    [IsScalarTower R (pdInfinityRing W) V] (s : V →+* L) (x y : L)
    (read : ∀ p : MvPolynomial (Fin 2) R,
      s (eval₂Hom (algebraMap R V)
        ![algebraMap (pdInfinityRing W) V (traceFrobT W),
          algebraMap (pdInfinityRing W) V (traceFrobZ W)] p) =
        eval₂Hom (algebraMap R L) ![x,y] p) (a : pdInfinityRing W) :
    ∃ p : MvPolynomial (Fin 2) R,
      eval₂Hom (algebraMap R (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] p = a ∧
      s (algebraMap (pdInfinityRing W) V a) = eval₂Hom (algebraMap R L) ![x,y] p := by
  obtain ⟨p,hp⟩ := firstDeuringRealInfExistsN7 W a
  refine ⟨p,hp,?_⟩
  rw [← hp]
  have e := firstDeuringRealInfinityPairN7 (algebraMap R (pdInfinityRing W))
    (algebraMap R V) (algebraMap (pdInfinityRing W) V) (RingHom.id V)
    (traceFrobT W) (traceFrobZ W) (algebraMap (pdInfinityRing W) V (traceFrobT W))
    (algebraMap (pdInfinityRing W) V (traceFrobZ W))
    (fun o => (IsScalarTower.toAlgHom R (pdInfinityRing W) V).commutes o) rfl rfl p
  exact (congrArg s e).trans (read p)

#print axioms firstDeuringRealInfExistsN7
#print axioms firstDeuringRealInfReadExistsN7
end Q484.Crystal.NeroFirstCopy
