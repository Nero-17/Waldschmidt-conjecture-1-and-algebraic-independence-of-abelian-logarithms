import Q484.Crystal.PairRealNoExceptionN7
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
theorem pairRealNoExceptionCupN7 [IsAlgClosed k] (flux : Q484.Spectral.fixedTerminalFlux Q484.OneEquation.ordinaryTargets) (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary) [IsAlgClosed K] [DecidableEq α] (p : ℕ) {F : Type} [Field F] [NumberField F] {Ω : Type} [Field Ω] [Algebra F Ω] [DecidableEq Ω] [Algebra Ω ℂ] [IsGalois F Ω] [Algebra F ℂ] [IsScalarTower F Ω ℂ] [CharZero Ω] [IsAlgClosed Ω] [Fact p.Prime] [Algebra F K] (root : F) (hroot : root^2 = -3) [NormedAlgebra ℚ_[p] K] {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ) (hp : p = 3)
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
    ∀ (C : Type) [AddCommGroup C] [Module K C] [Module ℚ C] [IsScalarTower ℚ K C]
      (ref : Basis (Fin 2) K C) (ρ₀ : D →ₐ[ℚ] Module.End K C)
      (comparison : ∀ i, C ≃ₗ[K] E i)
      (natural : ∀ i d x, comparison i (ρ₀ d x) = ρ i d (comparison i x))
      (cup : C →ₗ[K] C →ₗ[K] K) (alt : ∀ x, cup x x = 0)
      (nz : cup (ref 0) (ref 1) ≠ 0)
      (same : ∀ i, cup ((comparison i).symm (w i 0)) ((comparison i).symm (w i 1)) =
        cup (ref 0) (ref 1)),
    let U := fun i => LinearMap.toMatrix (w i) ref (comparison i).symm.toLinearMap
    (∃ (R : D →ₐ[ℚ] Frame K) (ζ j : D),
      (∀ d, R d = LinearMap.toMatrix ref ref (ρ₀ d)) ∧
      ζ ^ 2 + ζ + 1 = 0 ∧ j * ζ = ζ ^ 2 * j ∧ j ^ 2 = -1 ∧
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
  intro C hC hK hQ tower ref ρ₀ comparison natural cup alt nz same U three
  obtain ⟨R,ζ,j,readout,hζ,hj,hjj,diag,geom⟩ := three
  refine pairRealNoExceptionN7 (Ω := Ω) k flux seed p root hroot planes hp E H w b e ρ
    basis span coeff action L hL ?_
  refine ⟨R,ζ,j,U,hζ,hj,hjj,?_,?_,diag,geom⟩
  · intro i
    have value := pairRealCupValuesN7 ref (LinearEquiv.refl K C) cup alt
      ((comparison i).symm (w i 0)) ((comparison i).symm (w i 1))
    change cup ((comparison i).symm (w i 0)) ((comparison i).symm (w i 1)) =
      pairRealAreaN7 ref ((comparison i).symm (w i 0)) ((comparison i).symm (w i 1)) *
        cup (ref 0) (ref 1) at value
    have h := (exceptionCrystalAction (w i) ref (comparison i) (LinearEquiv.refl K C)
      (fun d => ρ₀ d) (pairRealAreaN7 ref) (pairRealAreaAltN7 ref)
      (pairRealAreaNormN7 ref) (by
        apply mul_right_cancel₀ nz
        rw [one_mul]
        exact value.symm.trans (same i))).1
    exact h
  · intro i d
    dsimp only [U]
    rw [readout, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    apply congrArg (LinearMap.toMatrix (w i) ref)
    apply LinearMap.ext
    intro y
    apply (comparison i).injective
    change comparison i ((comparison i).symm (ρ i d y)) =
      comparison i (ρ₀ d ((comparison i).symm y))
    rw [natural, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

#print axioms pairRealNoExceptionCupN7
end Q484.Crystal
