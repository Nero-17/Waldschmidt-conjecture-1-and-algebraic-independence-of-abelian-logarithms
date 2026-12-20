import Q484.Crystal.ExceptionNeroSquareDescent

namespace Q484.Crystal
open Matrix
variable {K : Type} [Field K] [CharZero K]

theorem exceptionNeroSquareRational (bar : K ≃+* K)
    (hb : ∀ x, bar (bar x) = x) (w : K) (hw : bar w = -w)
    (basis : ∀ x : K, ∃ r s : ℚ, x = (r : K) + (s : K)*w) (a b : K) :
    ∃ c : Matrix (Fin 2) (Fin 2) ℚ, ∀ σ : K →+* ℂ,
      let B := (!![a,bar a;b,bar b] : Matrix (Fin 2) (Fin 2) K).map σ
      ∀ i j, (c i j : ℂ) = B.det^2 *
        (B⁻¹ 0 i * B⁻¹ 1 j + B⁻¹ 1 i * B⁻¹ 0 j) := by
  let P : Matrix (Fin 2) (Fin 2) K := !![a,bar a;b,bar b]
  have rat (i j : Fin 2) : ∃ r : ℚ, P.det^2 *
      (P⁻¹ 0 i * P⁻¹ 1 j + P⁻¹ 1 i * P⁻¹ 0 j) = (r : K) :=
    exceptionNeroSquareDescent bar hb w hw basis a b i j
  choose c hc using rat
  refine ⟨Matrix.of c, ?_⟩
  intro σ B i j
  have inv (r t : Fin 2) : σ (P⁻¹ r t) = B⁻¹ r t := by
    have adj : σ (P.adjugate r t) = B.adjugate r t :=
      congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A r t) (σ.map_adjugate P)
    have det : σ P.det = B.det := σ.map_det P
    simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul,
      map_mul, map_inv₀, det, adj]
  have det : σ P.det = B.det := σ.map_det P
  simpa only [Matrix.of_apply, map_mul, map_pow, map_add, map_ratCast, inv, det] using
    congrArg σ (hc i j).symm

#print axioms exceptionNeroSquareRational
end Q484.Crystal
