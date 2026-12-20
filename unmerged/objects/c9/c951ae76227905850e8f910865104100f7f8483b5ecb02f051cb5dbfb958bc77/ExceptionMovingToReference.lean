import Q484.Crystal.ExceptionOriginal
import Q484.Crystal.ExceptionReverse
namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal MvPolynomial

variable {K α ι : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

/- Read the three standard chart coordinates per comparison matrix directly
from the rational anchor tests, retaining the prescribed reference action. -/
local notation "M₂" => Matrix (Fin 2) (Fin 2) K
open Filter Q484.Height Q484.General Q484.Main Q484.Scales Q484.Stopping Q484.Upper Q484.Criterion
theorem exceptionMovingToReference (M : α → ι → Frame K) (s : Finset α)
    (e : Fin s.card ≃ ↥s) (A : ι → Frame K)
    (spanA : Submodule.span K (Set.range A) = ⊤)
    (X : Fin s.card → Frame K) (detX : ∀ r, (X r).det = 1)
    (intertwine : ∀ r d, X r * M (e r) d = A d * X r)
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
  let Y := fun r => (X r).adjugate
  have detY : ∀ r, (Y r).det = 1 := by
    intro r
    unfold Y
    rw [Matrix.det_adjugate, detX, one_pow]
  have inter : ∀ r d, Y r * A d = M (e r) d * Y r := by
    intro r d
    calc
      _ = Y r * (A d * X r) * Y r := by
        unfold Y
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_adjugate, detX, one_smul, mul_one]
      _ = _ := by
        rw [← intertwine, ← Matrix.mul_assoc]
        unfold Y
        rw [Matrix.adjugate_mul, detX, one_smul, one_mul]
  obtain ⟨C,hc,U,hu,hcA⟩ := exceptionBetti k ρ E j basis A generated realize descend diag hab swap hq hn square
  let order : Fin (3 * s.card) ≃ Fin s.card × Fin 3 :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod, Nat.mul_comm])
  have h := many_standard (manyNode_independent k Y (exceptionReverse X (data.test hg hf he₀ detX)))
  obtain ⟨f,J,u,v,t,hu',hs,ht,hnz,hJ,hgen⟩ :=
    exceptionReferenceFamily (M := M) (s := s) e A spanA Y detY inter
      (chartIndex (fun _ => true) ∘ order) (h.comp order order.injective)
      C hc U hu hcA ρ E j basis generated realize descend diag hab swap hq hn square
  rw [cmReferenceIndex k M s f.e]
  exact (cmJointBounds f.A (fun r => M (f.e r)) f.spanA f.X f.detX f.intertwine
    f.pick f.free f.P f.hd f.U f.ha f.he J hu' hs ht hnz hJ hgen).symm

#print axioms exceptionMovingToReference
end Q484.Crystal
