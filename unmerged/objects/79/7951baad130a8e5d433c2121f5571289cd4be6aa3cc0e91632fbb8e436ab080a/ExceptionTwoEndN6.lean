import Q484.Crystal.ExceptionPeriodOriginN6
import Q484.Crystal.ExceptionBettiOriginN6
import Q484.Crystal.ExceptionTwoOperatorsN6
import Q484.Crystal.ExceptionIsogOriginN6
import Q484.Crystal.ExceptionHodgeOriginN6

namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal Module MvPolynomial
variable {K α κ γ : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

/-- Apply the two required cases of the period lower bound to the
actual transported operators. Representatives need not be fixed in advance. -/
theorem exceptionTwoEndN6 [DecidableEq α] (p : ℕ) {F : Type} [Field F] (curve : α → WeierstrassCurve.Affine F) (cls : WeierstrassCurve.Affine F → γ)
    (E H : α → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)] [∀ i, Module ℚ (E i)] [∀ i, IsScalarTower ℚ K (E i)]
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, Module ℚ (H i)] [∀ i, IsScalarTower ℚ K (H i)]
    (w : ∀ i, Basis (Fin 2) K (E i)) (b : ∀ i, Basis (Fin 2) K (H i))
    (e : ∀ i, E i ≃ₗ[K] H i) {D : Type} [Ring D] [Algebra ℚ D]
    (ρ : ∀ i, D →ₐ[ℚ] Module.End K (E i))
    (basis : κ → D) (span : Submodule.span ℚ (Set.range basis) = ⊤)
    (coeff : α → κ → Matrix (Fin 2) (Fin 2) k)
    (action : ∀ i d j, e i (ρ i (basis d) ((e i).symm (b i j))) =
      ∑ a, algebraMap k K (coeff i d a j) • b i a)
    (L : ∀ i, Submodule K (E i)) (hL : ∀ i, L i = Submodule.span K {w i 0})
    (v : ∀ i, E i) (hv : ∀ i, v i ∈ L i) (hn : ∀ i, v i ≠ 0) :
    let N := fun i d => LinearMap.toMatrix (w i) (w i) (ρ i d)
    (p ≠ 3 → ∀ t : Fin 2 → α, Function.Injective (cls ∘ curve ∘ t) →
      (6 : Cardinal) ≤ Algebra.trdeg k (periodField k (endoEntries (N ∘ t)) Finset.univ) + 1) →
    (p = 3 → ∀ i, ∃ (B : Frame K) (d j : D) (z u : k),
      B.det = 1 ∧ z ≠ u ∧
      B * N i d = !![algebraMap k K z,0;0,algebraMap k K u] * B ∧
      B * N i j = !![(0:K),1;-1,0] * B ∧
      ∀ f : MvPolynomial (Fin 1 × Fin 3) k, ∀ a : Fin 5 → ℕ,
        eval (neroEvenEntry (fun _ : Fin 1 => fiveShears (fun l => (a l : k)))) f ≠ 0 →
        aeval (neroEvenEntry (fun _ : Fin 1 => B)) f ≠ 0) →
    let exceptional := {i | ∃ (c : K) (a : Fin 2 → k), c ≠ 0 ∧
      ∀ j, (b i).dualBasis j (e i (v i)) = c * algebraMap k K (a j)}
    ((cls ∘ curve) '' exceptional).Subsingleton ∧ (p = 3 → exceptional = ∅) := by
  intro N pair single exceptional
  have hset : exceptional = {i | (b i).dualBasis 0 (e i (w i 0)) = 0 ∨
      (b i).dualBasis 1 (e i (w i 0)) / (b i).dualBasis 0 (e i (w i 0)) ∈
        Set.range (algebraMap k K)} := by
    ext i
    exact exceptionHodgeOriginN6 k (w i) (b i) (e i) (L i) (hL i) (v i) (hv i) (hn i)
  rw [hset]
  refine exceptionPeriodOriginN6 k p (cls ∘ curve) E H w b e ρ basis span
    (fun i => exceptionBettiOriginN6 k (b i) (e i) (ρ i) basis (coeff i) (action i))
    (fun hp => exceptionIsogOriginN6 k N curve cls (pair hp)) ?_
  intro hp i
  obtain ⟨B,d,j,z,u,det,hne,hc,hj,test⟩ := single hp i
  exact exceptionTwoOperatorsN6 k N i B det d j z u hne hc hj test

#print axioms exceptionTwoEndN6
end Q484.Crystal
