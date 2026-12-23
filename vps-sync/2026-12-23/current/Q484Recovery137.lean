import Q484Recovery137Cond
import Q484Recovery136
import JMapHeightN15Mark

namespace Q484.N15
open MvPolynomial Q484.Quant

theorem clearMarkedEvalActual {I A σ K : Type*} [Finite I] [AddCommGroup A]
    [Field K] [CharZero K] (φ : ℤ →+* K)
    (mark : I → A) (disk : I → AddSubgroup A)
    (localChoice : ∀ i, ∃ n : ℕ, 0 < n ∧ n • mark i ∈ disk i) :
    ∃ c : ℕ, 0 < c ∧
      (∀ i, c • mark i ∈ disk i ∧ ∀ n : ℕ, c ∣ n → n • mark i ∈ disk i) ∧
      ∀ (r : ℕ) (f : MvPolynomial σ ℤ), f.totalDegree ≤ r →
        (f ≠ 0 → (clearMarked c r f).support = f.support ∧
          clearMarked c r f ≠ 0 ∧ (clearMarked c r f).totalDegree = f.totalDegree ∧
          (clearMarked c r f).totalDegree ≤ r) ∧
        ∀ z : σ → K,
          eval (fun i => φ (c : ℤ) * z i) (MvPolynomial.map φ (clearMarked c r f)) =
            φ (c : ℤ) ^ r * eval z (MvPolynomial.map φ f) ∧
          (eval (fun i => φ (c : ℤ) * z i) (MvPolynomial.map φ (clearMarked c r f)) ≠ 0 ↔
            eval z (MvPolynomial.map φ f) ≠ 0) := by
  obtain ⟨c,hc,hd,hm⟩ := clearMarkedActual (σ := σ) mark disk localChoice
  refine ⟨c,hc,hd,?_⟩
  intro r f hr
  constructor
  · intro hf
    obtain ⟨hs,hn,he,hle,_⟩ := hm r f hf hr
    exact ⟨hs,hn,he,hle⟩
  intro z
  have eq : clearMarked c r f = n15ClearScale f r (c : ℤ) := rfl
  rw [eq]
  have hφ : φ (c : ℤ) ≠ 0 := by
    rw [map_natCast]
    exact Nat.cast_ne_zero.mpr hc.ne'
  refine ⟨n15_clear_scale_eval φ f r _ z hr, ?_, n15_clear_scale_nonzero φ f r _ z hr hφ⟩
  intro hn hz
  rw [n15_clear_scale_eval φ f r _ z hr, hz, mul_zero] at hn
  exact hn rfl

#print axioms clearMarkedEvalActual
end Q484.N15
