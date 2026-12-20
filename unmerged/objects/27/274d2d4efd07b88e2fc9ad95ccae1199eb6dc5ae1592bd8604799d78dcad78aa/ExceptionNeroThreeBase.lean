import Q484.Crystal.ExceptionNeroNoException
import Q484.Crystal.ExceptionNeroThree
import Q484.Crystal.ExceptionQuotient

namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal MvPolynomial

/-- The reference change C need not be algebraic. Test genericity on the
actual product, allowing independent choices of its sign at every end. -/
theorem exceptionNeroThreeBase (k : Type) [Field k] [CharZero k]
    {K α ι κ : Type} [Field K] [Algebra k K]
    (N : α → κ → Frame K) (M : α → ι → Frame K)
    (s : Finset α) (e : Fin s.card ≃ ↥s)
    (σ : α → κ ≃ ι) (T : α → (Matrix (Fin 2) (Fin 2) k)ˣ)
    (hT : ∀ x ∈ s, ∀ d, (algebraMap k K).mapMatrix (T x).val * N x d =
      M x (σ x d) * (algebraMap k K).mapMatrix (T x).val)
    (A U : ι → Frame K) (spanU : Submodule.span K (Set.range U) = ⊤)
    (hu : ∀ d i j, U d i j ∈ Set.range (algebraMap k K))
    (C : Frame K) (hc : C.det = 1) (change : ∀ d, C * U d = A d * C)
    (Y : Fin s.card → Frame K) (hy : ∀ r, (Y r).det = 1)
    (inter : ∀ r d, Y r * A d = M (e r) d * Y r)
    (flip : Fin s.card → Bool)
    (kernel : ∀ p : MvPolynomial (Slots (Fin s.card)) k,
      aeval (entries (fun r => (if flip r then -(Y r * C) else Y r * C).transpose)) p = 0 ↔
      p ∈ Ideal.span (Set.range (manyDet (σ:=Fin s.card) k))) :
    Algebra.trdeg k (periodField k (endoEntries N) s) = ((3*s.card : ℕ) : Cardinal) := by
  rw [exceptionQuotient k N M s σ T hT]
  refine exceptionNeroThree k M s e U spanU hu
    (fun r => (if flip r then -(Y r * C) else Y r * C).transpose) ?_ ?_ kernel
  · intro r
    rw [Matrix.det_transpose]
    have hd : (Y r * C).det = 1 := by rw [Matrix.det_mul, hy, hc, one_mul]
    split
    · rw [Matrix.det_fin_two] at hd ⊢
      simpa only [Matrix.neg_apply, neg_mul_neg] using hd
    · exact hd
  · intro r d
    rw [Matrix.transpose_transpose]
    have h : Y r * C * U d = M (e r) d * (Y r * C) := by
      rw [Matrix.mul_assoc, change, ← Matrix.mul_assoc, inter, Matrix.mul_assoc]
    split
    · rw [neg_mul, mul_neg, h]
    · exact h

#print axioms exceptionNeroThreeBase
end Q484.Crystal

namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal MvPolynomial

theorem exceptionNeroThreeActual (k : Type) [Field k] [CharZero k]
    {K α ι : Type} [Field K] [Algebra k K]
    (M : α → ι → Frame K) (s : Finset α) (e : Fin s.card ≃ ↥s)
    (g : ι → Frame K) (spanG : Submodule.span K (Set.range g) = ⊤)
    (ha : ∀ d i j, g d i j ∈ Set.range (algebraMap k K))
    (X : Fin s.card → Frame K) (detX : ∀ r, (X r).det = 1)
    (inter : ∀ r d, g d * X r = X r * M (e r) d)
    (kernel : ∀ p : MvPolynomial (Slots (Fin s.card)) k, aeval (entries X) p = 0 ↔
      p ∈ Ideal.span (Set.range (manyDet (σ:=Fin s.card) k))) :
    Algebra.trdeg k (periodField k (endoEntries M) s) = ((3*s.card : ℕ) : Cardinal) := by
  let N := fun i d => (M i d).transpose
  have eq : endoEntries M = endoEntries N := by
    funext i
    ext x
    constructor <;> rintro ⟨⟨d,a,b⟩,rfl⟩ <;> exact ⟨(d,b,a),rfl⟩
  rw [eq]
  refine exceptionNeroThree k N s e (fun d => (g d).transpose) ?_
    (fun d i j => ha d j i) X detX ?_ kernel
  · apply top_unique
    intro z _
    have hz : z.transpose ∈ Submodule.span K (Set.range g) := by rw [spanG]; trivial
    have aux : ∀ w ∈ Submodule.span K (Set.range g),
        w.transpose ∈ Submodule.span K (Set.range (fun d => (g d).transpose)) := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨d,rfl⟩ := hx
        exact Submodule.subset_span ⟨d,rfl⟩
      | zero => simp
      | add x y _ _ hx hy => rw [Matrix.transpose_add]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx => rw [Matrix.transpose_smul]; exact Submodule.smul_mem _ _ hx
    simpa only [Matrix.transpose_transpose] using aux _ hz
  · intro r d
    simpa only [Matrix.transpose_mul, N] using congrArg Matrix.transpose (inter r d)

#print axioms exceptionNeroThreeActual
end Q484.Crystal


namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal MvPolynomial

theorem exceptionNeroActualHodge (k : Type) [Field k] [CharZero k]
    {K α ι : Type} [Field K] [CharZero K] [Algebra k K]
    [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]
    (M : α → ι → Frame K)
    (data : ∀ s : Finset α, s.Nonempty →
      ∃ (e : Fin s.card ≃ ↥s) (g : ι → Frame K) (X : Fin s.card → Frame K),
        Submodule.span K (Set.range g) = ⊤ ∧
        (∀ d i j, g d i j ∈ Set.range (algebraMap k K)) ∧
        (∀ r, (X r).det = 1) ∧
        (∀ r d, g d * X r = X r * M (e r) d) ∧
        (∀ p : MvPolynomial (Slots (Fin s.card)) k, aeval (entries X) p = 0 ↔
          p ∈ Ideal.span (Set.range (manyDet (σ:=Fin s.card) k)))) :
    ∀ i (B : Frame K) (U : ι → Frame K), B.det ≠ 0 →
      (∀ d a b, U d a b ∈ Set.range (algebraMap k K)) →
      (∀ d, B * M i d = U d * B) → ¬ cmHodgeLine k B := by
  apply exceptionNeroOfThreeRank k M
  intro s hs
  obtain ⟨e,g,X,spanG,ha,detX,inter,kernel⟩ := data s hs
  exact exceptionNeroThreeActual k M s e g spanG ha X detX inter kernel

#print axioms exceptionNeroActualHodge
end Q484.Crystal
