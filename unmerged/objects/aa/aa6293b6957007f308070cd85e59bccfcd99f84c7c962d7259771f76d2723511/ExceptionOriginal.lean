import Q484.Crystal.ExceptionWindowBounds
import Q484.Crystal.ExceptionQuotient
namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal MvPolynomial

variable {K α ι : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

/- Read the three standard chart coordinates per comparison matrix directly
from the rational anchor tests, retaining the prescribed reference action. -/
local notation "M₂" => Matrix (Fin 2) (Fin 2) K
open Filter Q484.Height Q484.General Q484.Main Q484.Scales Q484.Stopping Q484.Upper Q484.Criterion
theorem exceptionOriginalBounds (M : α → ι → Frame K) (s : Finset α)
    (e : Fin s.card ≃ ↥s) (A : ι → Frame K)
    (spanA : Submodule.span K (Set.range A) = ⊤)
    (X : Fin s.card → Frame K) (detX : ∀ r, (X r).det = 1)
    (intertwine : ∀ r d, X r * A d = M (e r) d * X r)
    {F : Type} [Field F] [NumberField F]
    {Ω : Type} [Field Ω] [Algebra F Ω] [DecidableEq Ω] [Algebra Ω ℂ] [Normal F Ω]
    {E₀ : Option (Fin s.card) → WeierstrassCurve.Affine F}
    {betti : ∀ i, CurveBetti (E₀ i) Ω}
    {A₀ : Frame ℂ} {U₀ : Fin s.card → Frame ℂ}
    (data : ManyFullWindowInput betti X A₀ U₀)
    (hg : ∀ᶠ l in cofinite, GoodPlace betti l)
    (hf : A₀.det ≠ 0) (he₀ : ∀ i, A₀.det = (U₀ i).det)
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
    {κ : Type} (N : α → κ → Frame K) (σ : α → κ ≃ ι)
    (T : α → (Matrix (Fin 2) (Fin 2) k)ˣ)
    (hT : ∀ x ∈ s, ∀ d, (algebraMap k K).mapMatrix (T x).val * N x d =
      M x (σ x d) * (algebraMap k K).mapMatrix (T x).val) :
    Algebra.trdeg k (periodField k (endoEntries N) s) ≤ ((3 * s.card : ℕ) : Cardinal) ∧
    ((3 * s.card : ℕ) : Cardinal) ≤ Algebra.trdeg k (periodField k (endoEntries N) s) + 1 := by
  rw [exceptionQuotient k N M s σ T hT]
  exact exceptionWindowBounds k M s e A spanA X detX intertwine data hg hf he₀
    ρ E j basis generated realize descend diag hab swap hq hn square

/-- Use the original fields, allowing the reference and quotient to vary with s. -/
theorem exceptionOriginalUnique (N : α → ι → Frame K)
    (h : periodBounds k (endoEntries N)) :
    Set.Subsingleton {i | Algebra.trdeg k (cmOperatorField k (N i)) < 3} ∧
    Set.Subsingleton {i | ∃ (B : Frame K) (U : ι → Frame K), B.det ≠ 0 ∧
      (∀ d a b, U d a b ∈ Set.range (algebraMap k K)) ∧
      (∀ d, B * N i d = U d * B) ∧ cmHodgeLine k B} := by
  have one : Set.Subsingleton {i | Algebra.trdeg k (cmOperatorField k (N i)) < 3} :=
    fun _ hi _ hj => cmReferenceDefectOfBounds k N h hi hj
  refine ⟨one, ?_⟩
  rintro i ⟨B,U,hd,ha,he,hl⟩ j ⟨C,V,hc,hv,hf,hm⟩
  refine cmReferenceDefectOfBounds k N h ?_ ?_
  swap
  · exact ((cmOperatorUpper k C hc V (N j) hv hf).2 hm).trans_lt (by norm_num : (2 : Cardinal) < 3)
  exact ((cmOperatorUpper k B hd U (N i) ha he).2 hl).trans_lt (by norm_num : (2 : Cardinal) < 3)

#print axioms exceptionOriginalBounds
#print axioms exceptionOriginalUnique
end Q484.Crystal

