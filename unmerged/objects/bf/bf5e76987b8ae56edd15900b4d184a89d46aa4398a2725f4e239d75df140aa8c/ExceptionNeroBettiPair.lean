import Q484.Crystal.ExceptionNeroBettiMate
import Q484.Crystal.ExceptionNeroPairDescent
import Q484.Crystal.ExceptionNeroGridPermute

namespace Q484.Crystal

/-- The two rational rows are fixed before the independent inputs are
chosen. The same inputs then work at all simultaneous group elements. -/
theorem exceptionNeroBettiPair {K E I D : Type} [Field K] [CharZero K]
    [Field E] [Algebra E ℂ] [Fintype D] {n m : ℕ}
    (bar : K ≃+* K) (hb : ∀ x, bar (bar x) = x)
    (w : K) (hw : bar w = -w) (hd : w^2 = -3)
    (basis : ∀ x : K, ∃ r s : ℚ, x = (r : K) + (s : K)*w)
    (a b : K) (s t : D → Finset (Fin n)) (c : D → K)
    (τ : K →+* E) (port : Fin n → I) (port' : Fin m → I)
    (e : Fin n ≃ Fin m) (he : ∀ j, port' (e j) = port j) :
    let P : Matrix (Fin 2) (Fin 2) K := !![a,bar a;b,bar b]
    let σ := (algebraMap E ℂ).comp τ
    let φ := fun r : Fin n → Fin 2 =>
      σ (∑ d, P.det^(t d).card * c d * (∏ j ∈ s d, P⁻¹ 0 (r j)) *
        (∏ j ∈ t d, P⁻¹ 1 (r j)))
    let ψ := fun r : Fin n → Fin 2 =>
      σ (∑ d, P.det^(t d).card * bar (c d) * (∏ j ∈ s d, P⁻¹ 1 (r j)) *
        (∏ j ∈ t d, -P⁻¹ 0 (r j)))
    ∃ (p : (Fin n → Fin 2) → ℚ) (q : (Fin m → Fin 2) → ℚ),
      (∀ i, (p i : ℂ) = φ i + ψ i) ∧
      (∀ i, (q (neroGridPermute e i) : ℂ) = σ w * (φ i - ψ i)) ∧
      ∀ x y : (Fin n → Fin 2) → E,
        ∃ (u : (Fin n → Fin 2) → E) (v : (Fin m → Fin 2) → E), ∀ g : I → NeroSL ℂ,
        (∑ i, (p i : ℂ) * neroGridAction port g (algebraMap E ℂ ∘ u) i) +
        (∑ j, (q j : ℂ) * neroGridAction port' g (algebraMap E ℂ ∘ v) j) =
        (∑ i, φ i * neroGridAction port g (algebraMap E ℂ ∘ x) i) +
        (∑ i, ψ i * neroGridAction port g (algebraMap E ℂ ∘ y) i) := by
  intro P σ φ ψ
  obtain ⟨A,B,h⟩ := exceptionNeroBettiMate bar hb w hw basis a b s t c
  have hd' : (τ w)^2 = -3 := by
    simpa only [map_pow,map_neg,map_ofNat] using congrArg τ hd
  exact exceptionNeroPairDescent (τ w) hd' (neroGridPermute e) A B φ ψ
    (fun i => (h σ i).1) (fun i => (h σ i).2)
    (neroGridAction port) (neroGridAction port') (exceptionNeroGridPermute port port' e he)

#print axioms exceptionNeroBettiPair
end Q484.Crystal
