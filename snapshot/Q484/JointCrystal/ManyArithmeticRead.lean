import Q484.JointCrystal.ManyArithmeticPolynomial
import Q484.JointCrystal.ManyRationalRead

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Readout MvPolynomial Matrix
noncomputable section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {h : ℕ}

def manyArithmeticLetter (i : Letter σ) : MvPolynomial (Empty ⊕ Slots σ) ℚ :=
  i.1.elim (C ((1 : Frame ℚ) i.2.1 i.2.2)) (fun s => X (.inr (s,i.2)))

def manyArithmeticPoly (c : Words σ h → ℚ) : MvPolynomial (Empty ⊕ Slots σ) ℚ :=
  ∑ w, C (c w) * ∏ j, manyArithmeticLetter (w j)

theorem manyArithmeticPoly_eval (c : Words σ h → ℚ) {K : Type} [Field K] [CharZero K]
    (B : σ → Frame K) :
    aeval (manyEntries Empty.elim B) (manyArithmeticPoly c) =
      rationalFunctional K c (pureCoordinates (2*h) (manyJetBlock B *ᵥ manyDirection σ K)) := by
  have act (i : Letter σ) : (manyJetBlock B *ᵥ manyDirection σ K) i =
      (i.1.elim (1 : Frame K) B) i.2.1 i.2.2 := by
    rw [manyJetBlock,manyLeft_apply]
    exact congrArg (fun M : Frame K => M i.2.1 i.2.2) (Matrix.mul_one (i.1.elim (1 : Frame K) B))
  have el (i : Letter σ) : aeval (manyEntries Empty.elim B) (manyArithmeticLetter i) =
      (manyJetBlock B *ᵥ manyDirection σ K) i := by
    rw [act]
    rcases i with ⟨_|s,j,k⟩ <;>
      simp [manyArithmeticLetter, manyEntries, Matrix.one_apply, apply_ite]
  simp [manyArithmeticPoly, map_prod, el, rationalFunctional, pureCoordinates]

theorem manyArithmeticPoly_eq (p : MvPolynomial (Empty ⊕ Slots σ) ℚ)
    (c : Words σ h → ℚ)
    (read : ∀ (F : Frame ℂ) (A : σ → Frame ℂ), F.det ≠ 0 →
      rationalFunctional ℂ c (pairColumn h F A) =
        F.det ^ h * aeval (manyEntries Empty.elim (fun i => F⁻¹ * A i)) p) :
    manyArithmeticPoly c = p := by
  have eq (x : Empty ⊕ Slots σ → ℂ) : aeval x (manyArithmeticPoly c) = aeval x p := by
    let A : σ → Frame ℂ := fun s j k => x (.inr (s,j,k))
    have hx : x = manyEntries Empty.elim A := by
      funext i
      rcases i with i | ⟨s,j,k⟩
      · exact i.elim
      · rfl
    rw [hx,manyArithmeticPoly_eval]
    have act : manyJetBlock A *ᵥ manyDirection σ ℂ = pairEntry 1 A := by
      funext i
      rw [manyJetBlock,manyLeft_apply]
      exact congrArg (fun M : Frame ℂ => M i.2.1 i.2.2) (Matrix.mul_one (i.1.elim (1 : Frame ℂ) A))
    rw [act]
    change rationalFunctional ℂ c (pairColumn h 1 A) = _
    simpa using read 1 A (by simp)
  apply MvPolynomial.funext
  intro y
  apply (algebraMap ℚ ℂ).injective
  have e : (Algebra.ofId ℚ ℂ).comp (aeval y) = aeval (fun i => algebraMap ℚ ℂ (y i)) := by
    ext i
    simp
  have ee (q : MvPolynomial (Empty ⊕ Slots σ) ℚ) :
      algebraMap ℚ ℂ (eval y q) = aeval (fun i => algebraMap ℚ ℂ (y i)) q := by
    rw [← e, AlgHom.comp_apply, aeval_eq_eval]
    simp
  rw [ee,ee]
  exact eq _

theorem manyArithmetic_read (p : MvPolynomial (Empty ⊕ Slots σ) ℚ)
    (c : Words σ h → ℚ)
    (read : ∀ (F : Frame ℂ) (A : σ → Frame ℂ), F.det ≠ 0 →
      rationalFunctional ℂ c (pairColumn h F A) =
        F.det ^ h * aeval (manyEntries Empty.elim (fun i => F⁻¹ * A i)) p)
    {K : Type} [Field K] [CharZero K] (B : σ → Frame K) :
    aeval (manyEntries Empty.elim B) p =
      rationalFunctional K c (pureCoordinates (2*h) (manyJetBlock B *ᵥ manyDirection σ K)) := by
  rw [← manyArithmeticPoly_eq p c read, manyArithmeticPoly_eval]

end
end Q484.JointCrystal
