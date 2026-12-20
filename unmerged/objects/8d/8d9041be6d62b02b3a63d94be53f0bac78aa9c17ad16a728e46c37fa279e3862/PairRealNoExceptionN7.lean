import Q484.Crystal.PairRealThreeN7
namespace Q484.Crystal
open MulOpposite
open Q484.HeightFull Q484.Height.MarkedProjection
open scoped NumberField
open Filter Q484.Height Q484.General Q484.Main Q484.Scales Q484.Stopping Q484.Upper Q484.Criterion Q484.CrystalFull Q484.JointCrystal Module MvPolynomial
variable {K α κ γ : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

set_option maxHeartbeats 2200000
open NeroFirstCopy Q484.MixedSlots
theorem pairRealNoExceptionN7 [IsAlgClosed k] (flux : Q484.Spectral.fixedTerminalFlux Q484.OneEquation.ordinaryTargets) (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary) [IsAlgClosed K] [DecidableEq α] (p : ℕ) {F : Type} [Field F] [NumberField F] {Ω : Type} [Field Ω] [Algebra F Ω] [DecidableEq Ω] [Algebra Ω ℂ] [IsGalois F Ω] [Algebra F ℂ] [IsScalarTower F Ω ℂ] [CharZero Ω] [IsAlgClosed Ω] [Fact p.Prime] [Algebra F K] (root : F) (hroot : root^2 = -3) [NormedAlgebra ℚ_[p] K] {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ) (hp : p = 3)
    (E H : α → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)] [∀ i, Module ℚ (E i)] [∀ i, IsScalarTower ℚ K (E i)]
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, Module ℚ (H i)] [∀ i, IsScalarTower ℚ K (H i)]
    (w : ∀ i, Basis (Fin 2) K (E i)) (b : ∀ i, Basis (Fin 2) K (H i))
    (e : ∀ i, E i ≃ₗ[K] H i) {D : Type} [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    (ρ : ∀ i, D →ₐ[ℚ] Module.End K (E i))
    (basis : κ → D) (span : Submodule.span ℚ (Set.range basis) = ⊤)
    (coeff : α → κ → Matrix (Fin 2) (Fin 2) k)
    (action : ∀ i d j, e i (ρ i (basis d) ((e i).symm (b i j))) =
      ∑ a, algebraMap k K (coeff i d a j) • b i a)
    (L : ∀ i, Submodule K (E i)) (hL : ∀ i, L i = Submodule.span K {w i 0}) :
    let N := fun i d => LinearMap.toMatrix (w i) (w i) (ρ i d)
    (∃ (R : D →ₐ[ℚ] Frame K) (ζ j : D) (U : α → Frame K),
      ζ ^ 2 + ζ + 1 = 0 ∧ j * ζ = ζ ^ 2 * j ∧ j ^ 2 = -1 ∧
      (∀ i, (U i).det = 1) ∧ (∀ i x, U i * N i x = R x * U i) ∧
      R (2*ζ+1) = !![algebraMap F K root,0;0,-algebraMap F K root] ∧
      entry75LatticeExistence ∧ entry75ShortUniformization ∧ TraceTorsionCount.{0} 0 ∧
      ∃ (W : Fin 3 → WeierstrassCurve.Affine F) (_ : ∀ l, (W l).IsElliptic) (i₀ : Fin 3),
        (W i₀).a₁ = 0 ∧ (W i₀).a₂ = 0 ∧ (W i₀).a₄ = 0 ∧
      ∀ (d : ∀ l, CurveBetti (W l) Ω) (hi : ∀ l, LinearIndependent ℝ ![(d l).Λ (1,0),(d l).Λ (0,1)]),
        (∀ l, threeShiftParam d hi l) → (∀ l, 0 < ((d l).Λ (1,0) / (d l).Λ (0,1)).im) →
        (∀ l, (threeShiftPeriods d hi l).det = 2 * Real.pi * Complex.I) →
        PairRealMarkInputN7 (F := F) R ζ j U (threeShiftPeriods d hi i₀)) →
    ∀ i (x : E i), x ∈ L i → x ≠ 0 →
      ¬ ∃ (c : K) (a : Fin 2 → k), c ≠ 0 ∧
        ∀ j, (b i).dualBasis j (e i x) = c * algebraMap k K (a j) := by
  intro N three i x hx hn bad
  let v : ∀ l, E l := Function.update (fun l => w l 0) i x
  have vi : v i = x := by simp [v]
  have hv (l : α) : v l ∈ L l := by
    by_cases h : l = i
    · subst l
      rw [vi]
      exact hx
    · rw [hL l]
      simp only [v, Function.update_of_ne h]
      exact Submodule.subset_span (Set.mem_singleton _)
  have nz (l : α) : v l ≠ 0 := by
    by_cases h : l = i
    · subst l
      rw [vi]
      exact hn
    · simp only [v, Function.update_of_ne h]
      exact (w l).ne_zero 0
  have empty := (pairRealThreeN7 (Ω := Ω) k flux seed p root hroot planes
    (fun _ : Option α => (0 : F)) (fun _ => 0) (fun _ => ())
    E H w b e ρ basis span coeff action L hL v hv nz
    (fun h => False.elim (h hp)) (fun _ => three)).2 hp
  have mem : i ∈ {l | ∃ (c : K) (a : Fin 2 → k), c ≠ 0 ∧
      ∀ j, (b l).dualBasis j (e l (v l)) = c * algebraMap k K (a j)} := by
    simp only [Set.mem_setOf_eq, vi]
    exact bad
  rw [empty] at mem
  exact mem

#print axioms pairRealNoExceptionN7
end Q484.Crystal
