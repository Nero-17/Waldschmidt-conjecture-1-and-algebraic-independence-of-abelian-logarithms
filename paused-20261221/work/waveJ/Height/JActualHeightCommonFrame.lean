import IntegralLineConjugacy
namespace Q484.Crystal

theorem actualCommonFrame {K I : Type*} [Field K]
    (B P G : (Matrix (Fin 2) (Fin 2) K)ˣ)
    (A Φ piShort : I → Matrix (Fin 2) (Fin 2) K) (F : Matrix (Fin 2) (Fin 2) K)
    (commute : ∀ i, A i * F = F * A i)
    (reference : ∀ i, Φ i = P.val * G.val * A i * (G⁻¹).val * (P⁻¹).val)
    (transport : ∀ i, (B⁻¹).val * piShort i * B.val = Φ i) :
    let D := B * P * G
    ∀ i, piShort i = D.val * A i * (D⁻¹).val ∧
      piShort i * (D.val * F * (D⁻¹).val) = (D.val * F * (D⁻¹).val) * piShort i := by
  intro D i
  have hB : B.val * (B⁻¹).val = 1 := B.val_inv
  have hD : (D⁻¹).val * D.val = 1 := D.inv_val
  have he : piShort i = D.val * A i * (D⁻¹).val := by
    calc
      piShort i = B.val * ((B⁻¹).val * piShort i * B.val) * (B⁻¹).val := by
        rw [← mul_assoc B.val ((B⁻¹).val * piShort i) B.val,
          ← mul_assoc B.val (B⁻¹).val (piShort i), hB, one_mul,
          mul_assoc (piShort i) B.val (B⁻¹).val, hB, mul_one]
      _ = D.val * A i * (D⁻¹).val := by
        rw [transport, reference]
        change _ = (B.val * P.val * G.val) * A i * ((G⁻¹).val * ((P⁻¹).val * (B⁻¹).val))
        simp only [mul_assoc]
  have cancel (X : Matrix (Fin 2) (Fin 2) K) : (D⁻¹).val * (D.val * X) = X := by
    rw [← mul_assoc, hD, one_mul]
  refine ⟨he, ?_⟩
  rw [he]
  simp only [mul_assoc, cancel]
  simpa only [mul_assoc] using congrArg (fun X => D.val * X * (D⁻¹).val) (commute i)

end Q484.Crystal
