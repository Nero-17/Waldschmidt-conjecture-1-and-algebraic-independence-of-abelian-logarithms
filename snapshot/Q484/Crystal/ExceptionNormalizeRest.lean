import Q484.Crystal.ExceptionNormalize
import Q484.JointCrystal.CMReferenceDescent
import Q484.JointCrystal.CMReferenceJoint

namespace Q484.Crystal
open Q484.JointCrystal

variable {k K α ι : Type} [Field k] [Field K] [Algebra k K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

/-- The first normalized comparison transports the whole reference action
into the field of the moving actions. The remaining comparisons descend
entry by entry without choosing signs. -/
theorem exceptionNormalizeRest (F : IntermediateField k K)
    (A : ι → M₂) (B : α → ι → M₂) (N : α → M₂)
    (memB : ∀ r d i j, B r d i j ∈ F)
    (spanB : ∀ r, Submodule.span K (Set.range (B r)) = ⊤)
    (detN : ∀ r, (N r).det = 1)
    (inter : ∀ r d, N r * B r d = A d * N r)
    (r₀ : α) (h₀ : N r₀ 0 0 = 1)
    (d₀ j₀ : ι) (u v y z : K) (hu : u ≠ v) (mu : u ∈ F) (mv : v ∈ F)
    (diag : A d₀ = !![u, 0; 0, v]) (swap : A j₀ = !![0, y; z, 0]) :
    y ∈ F ∧ (∀ d i j, A d i j ∈ F) ∧
      ∀ r i j, IsAlgebraic F (N r i j) := by
  classical
  have hd := inter r₀ d₀
  have hj := inter r₀ j₀
  rw [diag] at hd
  rw [swap] at hj
  obtain ⟨mn,my⟩ := exceptionNormalizeMem F.toSubfield (N r₀) (B r₀ d₀) (B r₀ j₀)
    u v y z hu h₀ (detN r₀) hd hj mu mv (memB r₀ d₀) (memB r₀ j₀)
  have adj : ∀ i j, (N r₀).adjugate i j ∈ F := by
    intro i j
    rw [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · exact mn 1 1
    · exact F.neg_mem (mn 0 1)
    · exact F.neg_mem (mn 1 0)
    · exact mn 0 0
  have memA : ∀ d i j, A d i j ∈ F := by
    intro d i j
    have eq : N r₀ * B r₀ d * (N r₀).adjugate = A d := by
      rw [inter, Matrix.mul_assoc, Matrix.mul_adjugate, detN, one_smul, mul_one]
    rw [← eq, Matrix.mul_apply, Fin.sum_univ_two]
    apply F.add_mem
    · refine F.mul_mem ?_ (adj _ _)
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      exact F.add_mem (F.mul_mem (mn _ _) (memB _ _ _ _)) (F.mul_mem (mn _ _) (memB _ _ _ _))
    · refine F.mul_mem ?_ (adj _ _)
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      exact F.add_mem (F.mul_mem (mn _ _) (memB _ _ _ _)) (F.mul_mem (mn _ _) (memB _ _ _ _))
  exact ⟨my, memA, fun r => cmReferenceDescent F (B r) A (memB r) memA
    (spanB r) (N r) (detN r) (inter r)⟩

#print axioms exceptionNormalizeRest

theorem exceptionNormalizeSpan (A B : ι → M₂) (N : M₂)
    (spanA : Submodule.span K (Set.range A) = ⊤)
    (detN : N.det = 1) (inter : ∀ d, N * B d = A d * N) :
    Submodule.span K (Set.range B) = ⊤ := by
  have left : N.adjugate * N = 1 := by rw [Matrix.adjugate_mul, detN, one_smul]
  have transported (X : M₂) : N.adjugate * X * N ∈ Submodule.span K (Set.range B) := by
    have hx : X ∈ Submodule.span K (Set.range A) := by rw [spanA]; trivial
    induction hx using Submodule.span_induction with
    | mem m h =>
      obtain ⟨d,rfl⟩ := h
      rw [mul_assoc, ← inter, ← mul_assoc, left, one_mul]
      exact Submodule.subset_span ⟨d,rfl⟩
    | zero => simp
    | add a b _ _ ha hb =>
      rw [mul_add, add_mul]
      exact Submodule.add_mem _ ha hb
    | smul c a _ ha =>
      rw [mul_smul_comm, smul_mul_assoc]
      exact Submodule.smul_mem _ c ha
  apply top_unique
  intro X _
  have h := transported (N * X * N.adjugate)
  rwa [← mul_assoc, ← mul_assoc, left, one_mul, mul_assoc, left, mul_one] at h

theorem exceptionNormalizeFamily (k : Type) [Field k] [Algebra k K] {s : ℕ}
    (A : ι → M₂) (B : Fin s → ι → M₂) (N : Fin s → M₂)
    (spanA : Submodule.span K (Set.range A) = ⊤)
    (detN : ∀ r, (N r).det = 1)
    (inter : ∀ r d, N r * B r d = A d * N r)
    (r₀ : Fin s) (h₀ : N r₀ 0 0 = 1)
    (d₀ j₀ : ι) (u v y z : K) (hu : u ≠ v)
    (mu : u ∈ Set.range (algebraMap k K)) (mv : v ∈ Set.range (algebraMap k K))
    (diag : A d₀ = !![u, 0; 0, v]) (swap : A j₀ = !![0, y; z, 0]) :
    let F := ⨆ r, cmOperatorField k (B r)
    y ∈ F ∧ (∀ d i j, A d i j ∈ F) ∧ ∀ r i j, IsAlgebraic F (N r i j) := by
  obtain ⟨a,rfl⟩ := mu
  obtain ⟨b,rfl⟩ := mv
  exact exceptionNormalizeRest _ A B N (cmFamilyMem k B)
    (fun r => exceptionNormalizeSpan A (B r) (N r) spanA (detN r) (inter r))
    detN inter r₀ h₀ d₀ j₀ _ _ y z hu
    (IntermediateField.algebraMap_mem _ a) (IntermediateField.algebraMap_mem _ b) diag swap

#print axioms exceptionNormalizeSpan
#print axioms exceptionNormalizeFamily
end Q484.Crystal
