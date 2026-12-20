import Q484.Crystal.ExceptionCanonicalBounds
namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal MvPolynomial

variable {K α ι : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

local notation "M₂" => Matrix (Fin 2) (Fin 2) K
open Filter Q484.Height Q484.General Q484.Main Q484.Scales Q484.Stopping Q484.Upper Q484.Criterion
open Module TensorProduct
open Q484.SingleCrystal NumberField Q484.Smooth Q484.Tensor Q484.MovingCompare
open Q484.Division Q484.Readout
attribute [local instance] primeFact weierstrassAction
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

variable {κ : Type}
inductive ExceptionCanonicalSupply (N : α → κ → Frame K) (s : Finset α)
    (prime : ℕ) [Fact prime.Prime] : K → Prop where
  | mk {ι : Type} (M : α → ι → Frame K)
    (e : Fin s.card ≃ ↥s) (A : ι → Frame K)
    (spanA : Submodule.span K (Set.range A) = ⊤)
    (X : Fin s.card → Frame K)
    {C R : Type} [AddCommGroup C] [Module K C] [AddCommGroup R] [Module K R]
    (rB : Basis (Fin 2) K R) (ref : C ≃ₗ[K] R) (u : ι → Module.End K C)
    (rA : ∀ d, A d = LinearMap.toMatrix rB rB
      (ref.toLinearMap.comp ((u d).comp ref.symm.toLinearMap)))
    (Q : α → Type) [∀ x, AddCommGroup (Q x)] [∀ x, Module k (Q x)]
    (dB : ∀ x, Basis (Fin 2) k (Q x))
    (moving : ∀ x, C ≃ₗ[K] (K ⊗[k] Q x))
    (rM : ∀ x d, M x d = LinearMap.toMatrix ((dB x).baseChange K) ((dB x).baseChange K)
      ((moving x).toLinearMap.comp ((u d).comp (moving x).symm.toLinearMap)))
    (rX : ∀ i, (X i).transpose = LinearMap.toMatrix rB ((dB (e i)).baseChange K)
      (ref.symm.trans (moving (e i))).toLinearMap)
    (cup : ∀ x, (K ⊗[k] Q x) →ₗ[K] (K ⊗[k] Q x) →ₗ[K] K)
    (alt : ∀ x z, cup x z z = 0)
    (target : ∀ x, cup x ((dB x).baseChange K 0) ((dB x).baseChange K 1) = 1)
    (norm : ∀ x, cup x (moving x (ref.symm (rB 0))) (moving x (ref.symm (rB 1))) = 1)
    {F : Type} [Field F] [NumberField F]
    {Ω : Type} [Field Ω] [Algebra F Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    [IsGalois F Ω] [CharZero Ω] [IsAlgClosed Ω]
    {E₀ : Option (Fin s.card) → WeierstrassCurve.Affine F} {betti : ∀ i, CurveBetti (E₀ i) Ω}
    {A₀ : Frame ℂ} {U₀ : Fin s.card → Frame ℂ}
    {Base : Type} [Field Base] [NumberField Base]
    {place : Ideal (𝓞 Base)} [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})] {hf : A₀.det ≠ 0}
    (data : ManyPairCanonicalInput prime place betti X A₀ U₀ hf)
    (he : ∀ i, A₀.det = (U₀ i).det)
    (ell : ∀ i, (E₀ i).IsElliptic)
    (imag : ∃ i : F, i ^ 2 = -1)
    (fw : ∀ L : IntermediateField F Ω, ∀ [NumberField L], Q484.Local.complexBallApproximation L)
    (hg : ∀ᶠ l in cofinite, GoodPlace betti l)
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
    {D : Type} [Ring D] (ρ : D →+* M₂)
    (E : Subring D) (j : D) (basis : ι → D)
    (generated : ∀ d, basis d ∈ Subring.closure (insert j (E : Set D)))
    (realize : ∀ d, A d = ρ (basis d))
    (descend : ∀ x ∈ E, ρ x ∈ cmMatrices (⊥ : IntermediateField k K).toSubfield)
    (diag : ∀ x ∈ E, ρ x 0 1 = 0 ∧ ρ x 1 0 = 0)
    {a b q : K} (hab : a ≠ b)
    (swap : ρ j * !![a, 0; 0, b] = !![b, 0; 0, a] * ρ j)
    (hq : q ∈ (⊥ : IntermediateField k K)) (hn : q ≠ 0)
    (square : ρ (j * j) = q • (1 : M₂))
    (σ : α → κ ≃ ι)
    (V : α → Type) [∀ x, AddCommGroup (V x)] [∀ x, Module k (V x)]
    (bB : ∀ x, Basis (Fin 2) k (V x)) (pull : ∀ x, Q x ≃ₗ[k] V x)
    (W : α → Type) [∀ x, AddCommGroup (W x)] [∀ x, Module K (W x)]
    (src : ∀ x, W x ≃ₗ[K] (K ⊗[k] V x))
    (v : ∀ x, κ → Module.End K (W x)) (red : ∀ x, C →ₗ[K] W x)
    (rN : ∀ x d, N x d = LinearMap.toMatrix ((bB x).baseChange K) ((bB x).baseChange K)
      ((src x).toLinearMap.comp ((v x d).comp (src x).symm.toLinearMap)))
    (nat : ∀ x ∈ s, ∀ z, (pull x).toLinearMap.baseChange K (moving x z) = src x (red x z))
    (comm : ∀ x ∈ s, ∀ d z, v x d (red x z) = red x (u (σ x d) z)) :
    ExceptionCanonicalSupply N s prime (ρ j 0 1)

variable {prime : ℕ} [Fact prime.Prime]

theorem exceptionSupplyBounds (N : α → κ → Frame K) (s : Finset α) {x : K}
    (supply : ExceptionCanonicalSupply k N s prime x) :
    Algebra.trdeg k (periodField k (endoEntries N) s) ≤ ((3 * s.card : ℕ) : Cardinal) ∧
    ((3 * s.card : ℕ) : Cardinal) ≤ Algebra.trdeg k (periodField k (endoEntries N) s) + 1 ∧
    (x ∈ (⊥ : IntermediateField k K) →
      Algebra.trdeg k (periodField k (endoEntries N) s) = ((3 * s.card : ℕ) : Cardinal)) := by
  cases supply with
  | mk M e A spanA X rB ref u rA Q dB moving rM rX cup alt target norm data he ell imag fw hg
       planes ρ E j basis generated realize descend diag hab swap hq hn square σ V bB pull W src v red rN nat comm =>
    exact exceptionCanonicalBounds k M s e A spanA X rB ref u rA Q dB moving rM rX cup alt target norm
      data he ell imag fw hg planes ρ E j basis generated realize descend diag hab swap hq hn square
      N σ V bB pull W src v red rN nat comm

#print axioms exceptionSupplyBounds
end Q484.Crystal
