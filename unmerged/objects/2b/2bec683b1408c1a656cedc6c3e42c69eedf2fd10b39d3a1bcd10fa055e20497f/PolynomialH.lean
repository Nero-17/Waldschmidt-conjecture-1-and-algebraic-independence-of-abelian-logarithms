import Q484.General.Tensor
import Q484.Readout.JetBridge
import Q484.Criterion.Adjugate

namespace Q484.MixedSlots
open Q484.General Matrix MvPolynomial Q484.Readout Q484.Criterion
noncomputable section
variable {ι κ F L : Type} [Fintype κ] [DecidableEq κ] [Field F] [Field L]

def slotPolynomialH (k : ℕ) (K : Matrix κ κ (MvPolynomial ι F)) (e : (Fin k → κ) → F)
    (f : MvPolynomial ι F) (a : ι → F) (w : Fin k → κ) : MvPolynomial ι F :=
  K.det ^ k * C (e w) - f * C ((eval a f)⁻¹) *
    (tensorMatrix k K.adjugate *ᵥ (fun j => C ((tensorMatrix k (K.map (eval a)) *ᵥ e) j))) w
private theorem map_anchor (σ : F →+* L) (a : ι → F) (f : MvPolynomial ι F) :
    σ (eval a f) = eval₂Hom σ (σ ∘ a) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf => simp only [map_mul, eval_X, eval₂Hom_X', hf, Function.comp_apply]

variable (k : ℕ) (K : Matrix κ κ (MvPolynomial ι F)) (e : (Fin k → κ) → F)
  (f : MvPolynomial ι F) (a : ι → F)

theorem slotPolynomialH_eval (σ : F →+* L) (z : ι → L) :
    (fun w => eval₂Hom σ z (slotPolynomialH k K e f a w)) =
      (K.map (eval₂Hom σ z)).det ^ k • (σ ∘ e) -
        (eval₂Hom σ z f / eval₂Hom σ (σ ∘ a) f) •
          (tensorMatrix k (K.map (eval₂Hom σ z)).adjugate *ᵥ
            (tensorMatrix k (K.map (eval₂Hom σ (σ ∘ a))) *ᵥ (σ ∘ e))) := by
  have hadj : K.adjugate.map (eval₂Hom σ z) = (K.map (eval₂Hom σ z)).adjugate :=
    (eval₂Hom σ z).map_adjugate K
  have hdet : eval₂Hom σ z K.det = (K.map (eval₂Hom σ z)).det :=
    (eval₂Hom σ z).map_det K
  funext w
  rw [← hadj]
  simp only [slotPolynomialH, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, tensorMatrix,
    Matrix.of_apply, map_sub, map_prod, map_mul, map_pow, eval₂Hom_C, map_inv₀,
    map_anchor, div_eq_mul_inv, Matrix.mulVec, dotProduct, map_sum, Matrix.map_apply,
    Function.comp_apply, hdet]
theorem slotPolynomialH_true (σ : F →+* L) (z : ι → L)
    (hdet : (K.map (eval₂Hom σ z)).det = 1) (hf : eval₂Hom σ z f = 0) :
    (fun w => eval₂Hom σ z (slotPolynomialH k K e f a w)) =
      σ ∘ e := by
  rw [slotPolynomialH_eval, hf, hdet, one_pow, one_smul, zero_div, zero_smul, sub_zero]

def slotPolynomialSample (σ : F →+* ℂ) (D : Matrix κ κ ℂ) (z : ι → ℂ) :=
  tensorAction k (D * K.map (eval₂Hom σ z)) (σ ∘ e)

private theorem slotCancel (D A B : Matrix κ κ ℂ) (v : (Fin k → κ) → ℂ) :
    tensorAction k (D * A) (tensorMatrix k A.adjugate *ᵥ (tensorMatrix k B *ᵥ v)) =
      A.det ^ k • tensorAction k (D * B) v := by
  change tensorMatrix k (D * A) *ᵥ _ = A.det ^ k • (tensorMatrix k (D * B) *ᵥ v)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← tensorMatrix_mul, ← tensorMatrix_mul,
      ← Matrix.mul_assoc, Matrix.mul_assoc D A, Matrix.mul_adjugate, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, tensorMatrix_smul, Matrix.smul_mulVec]
theorem slotPolynomialH_complex (σ : F →+* ℂ) (D : Matrix κ κ ℂ) (z : ι → ℂ) :
    tensorAction k (D * K.map (eval₂Hom σ z))
      (fun w => eval₂Hom σ z (slotPolynomialH k K e f a w)) =
      (K.map (eval₂Hom σ z)).det ^ k •
        (slotPolynomialSample k K e σ D z -
          (eval₂Hom σ z f / eval₂Hom σ (σ ∘ a) f) • slotPolynomialSample k K e σ D (σ ∘ a)) := by
  rw [slotPolynomialH_eval, map_sub, map_smul, map_smul, slotCancel, smul_sub]
  unfold slotPolynomialSample
  rw [smul_comm (eval₂Hom σ z f / eval₂Hom σ (σ ∘ a) f)]
private theorem complex_eval (σ : F →+* ℂ) (z : ι → ℂ) (g : MvPolynomial ι F) :
    eval₂Hom σ z g = aeval z (MvPolynomial.map σ g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf => simp only [map_mul, eval₂Hom_X', hf, map_X, aeval_X]

theorem slotPolynomialH_grid {I : Type} (σ : F →+* ℂ) (D : Matrix κ κ ℂ)
    (nodes : I → ι → ℂ) (base : I) (hb : nodes base = σ ∘ a) (i : I) :
    tensorAction k (D * K.map (eval₂Hom σ (nodes i)))
      (fun w => eval₂Hom σ (nodes i) (slotPolynomialH k K e f a w)) =
      (K.map (eval₂Hom σ (nodes i))).det ^ k •
        (slotPolynomialSample k K e σ D (nodes i) -
          (aeval (nodes i) (MvPolynomial.map σ f) / aeval (nodes base) (MvPolynomial.map σ f)) •
            slotPolynomialSample k K e σ D (nodes base)) := by
  rw [slotPolynomialH_complex, hb, complex_eval σ (nodes i) f, complex_eval σ (σ ∘ a) f]

theorem slotPolynomialH_kernel (σ : F →+* ℂ) (D : Matrix κ κ ℂ) (z : ι → ℂ)
    (Φ : ((Fin k → κ) → ℂ) →L[ℂ] ℂ) (c : ℂ)
    (ha : eval₂Hom σ (σ ∘ a) f ≠ 0)
    (read : ∀ x, Φ (slotPolynomialSample k K e σ D x) = c * eval₂Hom σ x f) :
    tensorAction k (D * K.map (eval₂Hom σ z))
      (fun w => eval₂Hom σ z (slotPolynomialH k K e f a w)) ∈ LinearMap.ker Φ.toLinearMap := by
  rw [slotPolynomialH_complex, LinearMap.mem_ker]
  change Φ _ = 0
  simp only [map_smul, map_sub, read, smul_eq_mul]
  field_simp
  <;> ring

end
end Q484.MixedSlots

