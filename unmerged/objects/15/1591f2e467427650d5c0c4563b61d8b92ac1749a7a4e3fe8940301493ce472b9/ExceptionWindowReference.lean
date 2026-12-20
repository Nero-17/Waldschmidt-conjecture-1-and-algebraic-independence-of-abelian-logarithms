import Q484.Crystal.ExceptionReferenceFamily
import Q484.Crystal.ExceptionBetti
import Q484.Crystal.ExceptionManyGenerated
import Q484.JointCrystal.ManyFullWindow
namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal MvPolynomial

variable {K α ι : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

/- Read the three standard chart coordinates per comparison matrix directly
from the rational anchor tests, retaining the prescribed reference action. -/
local notation "M₂" => Matrix (Fin 2) (Fin 2) K
open Filter Q484.Height Q484.General Q484.Main Q484.Scales Q484.Stopping Q484.Upper Q484.Criterion
theorem exceptionWindowReference (M : α → ι → Frame K) (s : Finset α)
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
    (square : ρ (j * j) = q • (1 : M₂)) :
    ∃ f : CMFrame k M s, f.generator := by
  obtain ⟨C,hc,U,hu,hcA⟩ := exceptionBetti k ρ E j basis A generated realize descend diag hab swap hq hn square
  let order : Fin (3 * s.card) ≃ Fin s.card × Fin 3 :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod, Nat.mul_comm])
  have h := many_standard (manyNode_independent k X (data.test hg hf he₀ detX))
  exact exceptionReferenceFamily (M := M) (s := s) e A spanA X detX intertwine
    (chartIndex (fun _ => true) ∘ order) (h.comp order order.injective)
    C hc U hu hcA ρ E j basis generated realize descend hab swap hq hn square

#print axioms exceptionWindowReference
end Q484.Crystal
