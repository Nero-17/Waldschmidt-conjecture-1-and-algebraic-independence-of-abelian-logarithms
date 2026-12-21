import Q484.Unnumbered.EllipticExampleN6
import Q484.Unnumbered.EllipticActualPrimeN7
import Q484.Main.Waldschmidt

namespace Q484.Unnumbered
open Q484.Geometry MvPolynomial Matrix AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj

theorem elliptic_four_actual (main : allPlacesUniversalLogarithm)
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    {L : Type} [NontriviallyNormedField L] [CharZero L]
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    [Algebra K L] (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {A : AbelianVariety K} {E : VectorExtension A} (hu : E.universal)
    (dim : topologicalKrullDim A.variety.left ≤ 1)
    {chart : E.parameters (Fin 2)} (hc : E.goodParameters chart)
    {l : E.points →+ (Fin 2 → L)} (hl : E.normalizedLog p chart l)
    {R : E.points} (hnt : ∀ n : ℤ, n • E.project (fieldSource K) R = 0 → n = 0)
    {Y : E.points} {c : K} (hy : l Y = ![0,algebraMap K L c]) :
    RingHom.ker (aeval ![l R 0,l R 1,l (2 • R + Y) 0,l (2 • R + Y) 1] :
      MvPolynomial (Fin 4) K →ₐ[K] L) =
      Ideal.span {X 2 - 2 * X 0, X 3 - 2 * X 1 - C c} := by
  obtain ⟨g,hg,hi⟩ := (main K p L dense A E hu).2 2 chart hc
  have eq := (E.exists_unique_normalizedLog (L := L) p chart hc).unique hg hl
  subst g
  have hind : AlgebraicIndependent K ![l R 0,l R 1] := by
    have he : ![l R 0,l R 1] = l R := by
      funext i
      fin_cases i <;> rfl
    rw [he]
    exact hi R (elliptic_nontorsion_dense A dim (E.project (fieldSource K) R) hnt)
  have h0 : l Y 0 = 0 := congrFun hy 0
  have h1 : l Y 1 = algebraMap K L c := congrFun hy 1
  simpa only [map_add, map_nsmul, Pi.add_apply, Pi.smul_apply, two_nsmul, h0, h1,
    add_zero, two_mul] using elliptic_example (l R 0) (l R 1) c hind

end Q484.Unnumbered
#print axioms Q484.Unnumbered.elliptic_four_actual
