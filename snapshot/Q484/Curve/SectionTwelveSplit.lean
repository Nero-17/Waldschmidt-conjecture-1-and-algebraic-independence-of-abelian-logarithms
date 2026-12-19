import Q484.Curve.SectionTwelveSplitPermutation
import Q484.Curve.SectionTwelveSplitPair
import Q484.Curve.SectionTwelveSplitInner
import Q484.Curve.SigmaSimpleProjection
namespace Q484.Curve
open scoped TensorProduct Classical
set_option maxHeartbeats 2400000
variable {F D σ τ : Type*} [Field F] [CharZero F] [Ring D] [Algebra ℚ D]
    {n d : ℕ} [NeZero n]

private theorem splitProjectionZero (a : σ → ℕ)
    (T : (Fin d → F) ≃ₗ[F] ((Σ s : σ, Fin n × Fin (a s)) → F))
    (i : σ) (y x : Fin d → F)
    (h : ∀ j, simpleProjection a T j y = (Pi.single i 1 : σ → Matrix (Fin n) (Fin n) F) j *
      simpleProjection a T j x) : y = 0 ↔ simpleProjection a T i x = 0 := by
  constructor
  · rintro rfl
    simpa using (h i).symm
  · intro hx
    apply T.injective
    rw [map_zero]
    funext j
    obtain ⟨j,r,c⟩ := j
    have he : simpleProjection a T j y = 0 := by
      rw [h]
      by_cases hji : j = i
      · subst j; simp [hx]
      simp [Pi.single_apply,hji]
    exact congrArg (fun M => M r c) he

theorem sectionTwelveSplit (a : σ → ℕ) (b : τ → ℕ)
    (T : (Fin d → F) ≃ₗ[F] ((Σ s : σ, Fin n × Fin (a s)) → F))
    (U : (Fin d → F) ≃ₗ[F] ((Σ s : τ, Fin n × Fin (b s)) → F))
    (ρ : D → Module.End F (Fin d → F))
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F))
    (W' : (F ⊗[ℚ] D) ≃ₐ[F] (τ → Matrix (Fin n) (Fin n) F))
    (act : ∀ t s x, simpleProjection a T s (ρ t x) =
      W ((1 : F) ⊗ₜ[ℚ] t) s * simpleProjection a T s x)
    (act' : ∀ t s x, simpleProjection b U s (ρ t x) =
      W' ((1 : F) ⊗ₜ[ℚ] t) s * simpleProjection b U s x) :
    ∃ e : σ ≃ τ, ∀ s, a s = b (e s) ∧ ∃ (P : Matrix (Fin n) (Fin n) F)
      (Q : Matrix (Fin (a s)) (Fin (b (e s))) F) (R : Matrix (Fin (b (e s))) (Fin (a s)) F),
      IsUnit P ∧ Q * R = 1 ∧ R * Q = 1 ∧ ∀ x,
        simpleProjection b U (e s) x = P * simpleProjection a T s x * Q := by
  have lift (x : Fin d → F) (z : F ⊗[ℚ] D) :
      ∃ y, (∀ i, simpleProjection a T i y = W z i * simpleProjection a T i x) ∧
        ∀ i, simpleProjection b U i y = W' z i * simpleProjection b U i x := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0,by simp,by simp⟩
    | add z w hz hw =>
      obtain ⟨y,hy,hgy⟩ := hz
      obtain ⟨v,hv,hgv⟩ := hw
      refine ⟨y+v,fun i => ?_,fun i => ?_⟩
      · rw [map_add,hy,hv,map_add,Pi.add_apply,Matrix.add_mul]
      · rw [map_add,hgy,hgv,map_add,Pi.add_apply,Matrix.add_mul]
    | tmul c r =>
      have ht : c ⊗ₜ[ℚ] r = c • ((1 : F) ⊗ₜ[ℚ] r) := by
        rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      refine ⟨c • ρ r x,fun i => ?_,fun i => ?_⟩
      · rw [ht,map_smul W,Pi.smul_apply,map_smul (simpleProjection a T i),act,Matrix.smul_mul]
      · rw [ht,map_smul W',Pi.smul_apply,map_smul (simpleProjection b U i),act',Matrix.smul_mul]
  let f := W.symm.trans W'
  obtain ⟨e,he⟩ := splitPermutation f.toRingEquiv
  refine ⟨e,fun s => ?_⟩
  have ker (x) : simpleProjection a T s x = 0 ↔ simpleProjection b U (e s) x = 0 := by
    obtain ⟨y,hy,hz⟩ := lift x (W.symm (Pi.single s 1))
    rw [W.apply_symm_apply] at hy
    have h : W' (W.symm (Pi.single s 1)) = Pi.single (e s) 1 := he s
    rw [h] at hz
    exact (splitProjectionZero a T s y x hy).symm.trans (splitProjectionZero b U (e s) y x hz)
  let g := (Pi.evalAlgHom F (fun _ : τ => Matrix (Fin n) (Fin n) F) (e s)).comp
    (f.toAlgHom.comp (Pi.constAlgHom F σ (Matrix (Fin n) (Fin n) F)))
  obtain ⟨P,hP⟩ := splitMatrixInner g
  have step (M : Matrix (Fin n) (Fin n) F) (x) :
      ∃ y, simpleProjection a T s y = M * simpleProjection a T s x ∧
        P.inv * simpleProjection b U (e s) y = M * (P.inv * simpleProjection b U (e s) x) := by
    obtain ⟨y,hy,hz⟩ := lift x (W.symm (fun _ => M))
    rw [W.apply_symm_apply] at hy
    refine ⟨y,hy s,?_⟩
    rw [hz]
    have hg : W' (W.symm (fun _ => M)) (e s) = g M := by rfl
    rw [hg]
    have h : P.inv * g M = M * P.inv := by
      calc
        _ = P.inv * (g M * P.val) * P.inv := by
          rw [Matrix.mul_assoc,Matrix.mul_assoc,P.val_inv,Matrix.mul_one]
        _ = _ := by rw [hP,← Matrix.mul_assoc,P.inv_val,Matrix.one_mul]
    rw [← Matrix.mul_assoc,h,Matrix.mul_assoc]
  obtain ⟨eq,Q,R,l,r,trans⟩ := splitPair _ _ (simpleProjection_surjective a T s)
    (simpleProjection_surjective b U (e s)) ker P step
  exact ⟨eq,P.val,Q,R,P.isUnit,l,r,trans⟩

end Q484.Curve
