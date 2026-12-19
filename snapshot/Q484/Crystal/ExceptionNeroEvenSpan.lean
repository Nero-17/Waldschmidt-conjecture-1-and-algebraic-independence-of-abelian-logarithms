import Q484.Crystal.ExceptionNeroEvenRelation
import Q484.Crystal.ExceptionBettiChange

namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal MvPolynomial

theorem neroEvenSpan (k : Type) [Field k] {K ι : Type} [Field K] [Algebra k K]
    {s : ℕ} (B : Fin s → Frame K) (F : IntermediateField k K)
    (low : Algebra.trdeg k F < ((3*s : ℕ) : Cardinal))
    (det : ∀ i, (B i).det = 1)
    (g : ι → Frame K) (M : Fin s → ι → Frame K)
    (spanG : Submodule.span K (Set.range g) = ⊤)
    (ha : ∀ d a b, g d a b ∈ Set.range (algebraMap k K))
    (hm : ∀ i d a b, M i d a b ∈ F)
    (inter : ∀ i d, g d * B i = B i * M i d) :
    ∃ p : MvPolynomial (Fin s × Fin 3) k, p ≠ 0 ∧ aeval (neroEvenEntry B) p = 0 := by
  have descend (T : Frame K) (ht : ∀ a b, T a b ∈ F) (i : Fin s) :
      ∃ R : Frame K, B i * R = T * B i ∧ ∀ a b, R a b ∈ F := by
    have left : (B i).adjugate * B i = 1 := by rw [Matrix.adjugate_mul, det, one_smul]
    have right : B i * (B i).adjugate = 1 := by rw [Matrix.mul_adjugate, det, one_smul]
    have hC (d : ι) : (B i).adjugate * g d = M i d * (B i).adjugate := by
      calc
        _ = (B i).adjugate * g d * (B i * (B i).adjugate) := by rw [right,mul_one]
        _ = _ := by rw [← mul_assoc, mul_assoc _ (g d), inter, ← mul_assoc, left, one_mul]
    have hg (d : ι) (a b : Fin 2) : g d a b ∈ F := by
      obtain ⟨x,hx⟩ := ha d a b
      rw [← hx]
      exact F.algebraMap_mem x
    obtain ⟨c,hc,Y,hy,mem,eq⟩ := exceptionBettiChange (↥F) g (M i) g spanG
      (B i).adjugate 1 (by rw [Matrix.det_adjugate, det, one_pow]; exact one_ne_zero)
      (by simp) (fun d a b => ⟨⟨_,hm i d a b⟩,rfl⟩)
      (fun d a b => ⟨⟨_,hg d a b⟩,rfl⟩) hC (fun d => by simp)
    have ey : Y = c • B i := by
      have h := congrArg (fun Z : Frame K => Z * B i) eq
      simpa only [mul_assoc, left, mul_one, smul_mul_assoc, one_mul] using h
    have my (a b : Fin 2) : Y a b ∈ F := by
      obtain ⟨x,hx⟩ := mem a b
      rw [← hx]
      exact x.property
    have md : Y.det ∈ F := by
      rw [Matrix.det_fin_two]
      exact F.sub_mem (F.mul_mem (my _ _) (my _ _)) (F.mul_mem (my _ _) (my _ _))
    have ma (a b : Fin 2) : Y.adjugate a b ∈ F := by
      rw [Matrix.adjugate_fin_two]
      fin_cases a <;> fin_cases b
      · exact my 1 1
      · exact F.neg_mem (my 0 1)
      · exact F.neg_mem (my 1 0)
      · exact my 0 0
    let R := Y.det⁻¹ • (Y.adjugate * T * Y)
    refine ⟨R, ?_, ?_⟩
    · have hr : Y * R = T * Y := by
        unfold R
        rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, Matrix.mul_adjugate,
          smul_mul_assoc, one_mul, smul_mul_assoc, inv_smul_smul₀ hy]
      have hr' : c • (B i * R) = c • (T * B i) := by
        calc
          _ = (c • B i) * R := (smul_mul_assoc c (B i) R).symm
          _ = T * (c • B i) := by rw [← ey]; exact hr
          _ = _ := mul_smul_comm _ _ _
      have h := congrArg (fun Z : Frame K => c⁻¹ • Z) hr'
      simpa only [inv_smul_smul₀ hc] using h
    · intro a b
      change Y.det⁻¹ * (Y.adjugate * T * Y) a b ∈ F
      apply F.mul_mem (F.inv_mem md)
      rw [Matrix.mul_apply]
      apply F.sum_mem
      intro j _
      refine F.mul_mem ?_ (my _ _)
      rw [Matrix.mul_apply]
      exact F.sum_mem fun l _ => F.mul_mem (ma _ _) (ht _ _)
  choose P hp pm using descend !![(0:K),0;1,0] (by intro a b; fin_cases a <;> fin_cases b <;> simp)
  choose Q hq qm using descend !![(1:K),0;0,0] (by intro a b; fin_cases a <;> fin_cases b <;> simp)
  exact neroEvenRelation k B F low det P Q hp hq pm qm

#print axioms neroEvenSpan
end Q484.Crystal
