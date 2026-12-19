import Q484.Crystal.ExceptionNeroModeMate

namespace Q484.Crystal

/-- Descent on the actual function space. The two independent copies use
the inputs x and w • x. Only the original image needs a membership proof. -/
theorem exceptionNeroFixedPair {L H J : Type} [Field L] [CharZero L]
    (bar : L ≃+* L) (hb : ∀ z, bar (bar z) = z)
    (w : L) (hw : w ≠ 0) (hbar : bar w = -w)
    (k : H → H) (F M : (J → L) →ₗ[L] (H → L))
    (mate : ∀ x h, bar (F x (k h)) = M (bar ∘ x) h)
    (even : ∀ x h, F x (k (k h)) = F x h)
    (B : Submodule L (H → L))
    (stable : ∀ f ∈ B, (fun h => bar (f (k h))) ∈ B)
    (inside : LinearMap.range F ≤ B) :
    let P := (2 : L)⁻¹ • (F + M)
    let Q := (2 * w)⁻¹ • (F - M)
    (∀ x h, bar (P x (k h)) = P (bar ∘ x) h) ∧
    (∀ x h, bar (Q x (k h)) = Q (bar ∘ x) h) ∧
    (∀ x, P x + Q (w • x) = F x) ∧
    LinearMap.range F ≤ LinearMap.range (P.coprod Q) ∧
    LinearMap.range (P.coprod Q) ≤ B := by
  intro P Q
  have inv (x : J → L) : bar ∘ (bar ∘ x) = x := funext fun j => hb (x j)
  have back (x : J → L) (h : H) : bar (M x (k h)) = F (bar ∘ x) h := by
    have e := mate (bar ∘ x) (k h)
    rw [inv, even] at e
    rw [← e, hb]
  have recover (x : J → L) : P x + Q (w • x) = F x := by
    rw [map_smul]
    funext h
    simp only [P, Q, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    <;> ring
  refine ⟨?_, ?_, recover, ?_, ?_⟩
  · intro x h
    simp only [P, LinearMap.smul_apply, LinearMap.add_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, map_ofNat, map_add, mate, back]
    ring
  · intro x h
    simp only [Q, LinearMap.smul_apply, LinearMap.sub_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, map_ofNat, map_sub, mate, back, hbar,
      mul_neg, inv_neg]
    ring
  · rintro _ ⟨x, rfl⟩
    exact ⟨(x, w • x), recover x⟩
  · have hf (x : J → L) : F x ∈ B := inside ⟨x, rfl⟩
    have hm (x : J → L) : M x ∈ B := by
      have e : (fun h => bar (F (bar ∘ x) (k h))) = M x := by
        funext h
        rw [mate, inv]
      rw [← e]
      exact stable _ (hf _)
    rintro _ ⟨⟨x,y⟩, rfl⟩
    exact B.add_mem (B.smul_mem (2 : L)⁻¹ (B.add_mem (hf x) (hm x)))
      (B.smul_mem (2 * w)⁻¹ (B.sub_mem (hf y) (hm y)))

#print axioms exceptionNeroFixedPair
end Q484.Crystal
