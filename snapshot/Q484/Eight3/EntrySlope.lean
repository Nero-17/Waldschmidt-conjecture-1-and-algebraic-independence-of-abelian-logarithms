import Q484.Signed.Matrix
import Q484.Signed.FieldUnits

namespace Q484.Signed

/-- Apply the no-root condition before extending the coefficient field. -/
theorem cm_entry_slope_inputs {I R K L : Type*} [Field R] [Field K] [Field L] [CharZero K]
    (φ : R →+* L) (ψ : K →+* L) {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (a : I → ℤ) (ha : ∀ i, (p : ℤ) ∣ a i)
    (A B C D : I → R) (B' : I → K) (hb : ∀ i, ψ (B' i) = φ (B i))
    (tr : ∀ i, A i + D i = (a i : R) / p)
    (det : ∀ i, A i * D i - B i * C i = 1 / (p : R))
    (irr : ∀ i, ∀ t : R, t ^ 2 - (a i : R) / p * t + 1 / (p : R) ≠ 0) :
    (∀ i, (p : K) - ((a i : K) - 1)^2 ≠ 0) ∧
    (∀ i, 2 - (a i : K) ≠ 0) ∧
    (∀ i, B' i ≠ 0) ∧
    (∀ i, ((p : K) - ((a i : K) - 1)^2) * ((1 - (p : K)) / p) -
      (2 - (a i : K)) * (2 - (a i : K)) ≠ 0) := by
  refine ⟨fun i => (signedFieldNonzero K hp (a i) (ha i)).1,
    fun i => (signedFieldNonzero K hp (a i) (ha i)).2.1, ?_, ?_⟩
  · intro i
    have hne := (signedFrobEntries (p : R) (a i : R) (A i) (B i) (C i) (D i)
      (tr i) (det i) (irr i)).1
    intro h
    apply hne
    apply φ.injective
    rw [← hb i, h, map_zero, map_zero]
  · intro i
    have hn : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have h := (signedFieldNonzero K hp (a i) (ha i)).2.2
    have hd : (signedMatrix (p : K) (a i : K)).det ≠ 0 := by
      rw [signedMatrix_det _ _ hn]
      exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ h)) hn
    simpa [signedMatrix, Matrix.det_fin_two] using hd

end Q484.Signed

