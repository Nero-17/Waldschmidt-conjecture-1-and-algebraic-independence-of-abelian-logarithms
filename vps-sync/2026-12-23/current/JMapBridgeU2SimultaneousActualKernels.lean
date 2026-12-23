import ShiftU2Ideal
import Q484.Main.IntroFour
import Q484.Unnumbered.EllipticPrimeN7

namespace Q484.Unnumbered
open Q484.Geometry Q484.Mixed MvPolynomial Matrix AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj

/-- U2, line 78, in ShiftU2.lean. At the joint kernel computation, call
u2SimultaneousActualKernels with the original embedding, chart, logarithms
and pointwise coordinate proof hy. Replace the sole missing parameter
mainN14 by the checked allPlacesMixedLogarithm result of N14, remove it
from the U2 interface and recheck both kernels together. -/
theorem u2SimultaneousActualKernels (mainN14 : allPlacesMixedLogarithm)
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    {L : Type} [NontriviallyNormedField L] [CharZero L]
    {p : ℕ} [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    [emb : Algebra K L] (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {A : AbelianVariety K} {E : VectorExtension A} (hu : E.universal)
    (dim : topologicalKrullDim A.variety.left ≤ 1)
    {chart : E.parameters (Fin 2)} (hc : E.goodParameters chart)
    {l : E.points →+ (Fin 2 → L)} (hl : E.normalizedLog p chart l)
    {f : Kˣ →* Multiplicative L} (hf : NormalizedLog p (algebraMap K L) f)
    (c : K) :
    ∀ R : E.points, (∀ n : ℤ, n • E.project (fieldSource K) R = 0 → n = 0) →
    ∀ Y : E.points, l Y = ![0,algebraMap K L c] →
    ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), ℓ ≠ p →
    let a := Units.mk0 (ℓ : K) (by exact_mod_cast hℓ.ne_zero)
    RingHom.ker (aeval ![l R 0,l R 1,l (2 • R + Y) 0,l (2 • R + Y) 1] :
      MvPolynomial (Fin 4) K →ₐ[K] L) =
      Ideal.span {X 2 - 2 * X 0, X 3 - 2 * X 1 - C c} ∧
    RingHom.ker (aeval ![l R 0,l R 1,l (2 • R + Y) 0,l (2 • R + Y) 1,(f a).toAdd] :
      MvPolynomial (Fin 5) K →ₐ[K] L) =
      Ideal.span {X 2 - 2 * X 0, X 3 - 2 * X 1 - C c} := by
  obtain ⟨g,hg,mixed⟩ := (mainN14 K p L dense A E hu).2 2 chart hc
  have eq := (E.exists_unique_normalizedLog (L := L) p chart hc).unique hg hl
  subst g
  intro R hnt Y hy ℓ hℓ hne a
  let b := Units.mk0 (p : K) (by exact_mod_cast hp.out.ne_zero)
  have hd := elliptic_nontorsion_dense A dim (E.project (fieldSource K) R) hnt
  have hi := mixed R hd Unit b rfl (fun _ => a)
    (elliptic_prime_modP hp.out hℓ hne a b rfl rfl) f hf
  let idx : Fin 3 → Fin 2 ⊕ Unit := ![Sum.inl 0, Sum.inl 1, Sum.inr ()]
  have inj : Function.Injective idx := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [idx]
  have three : AlgebraicIndependent K ![l R 0,l R 1,(f a).toAdd] := by
    have cols : ![l R 0,l R 1,(f a).toAdd] =
        (Sum.elim (l R) (fun _ : Unit => (f a).toAdd)) ∘ idx := by
      funext i
      fin_cases i <;> rfl
    rw [cols]
    exact hi.comp idx inj
  have h0 : l Y 0 = 0 := congrFun hy 0
  have h1 : l Y 1 = algebraMap K L c := congrFun hy 1
  simpa only [map_add, map_nsmul, Pi.add_apply, Pi.smul_apply, two_nsmul,
    h0, h1, add_zero, two_mul] using shiftU2Ideal (l R 0) (l R 1) (f a).toAdd c three

#print axioms u2SimultaneousActualKernels
end Q484.Unnumbered
