import Q484.Crystal.ExceptionNeroFlatMate
import Q484.Crystal.ExceptionNeroGateDouble
import Q484.Crystal.ExceptionFourDescent
import Q484.Crystal.ExceptionNeroFirstComplexRead

namespace Q484.Crystal.NeroFirstCopy
open Q484.Tensor Finset
variable {L J : Type} [Field L] [CharZero L] {k : ℕ}

theorem firstComplexFixed (bar : L ≃+* L) (hb : ∀ x, bar (bar x) = x)
    (w₀ : L) (hw : bar w₀ = -w₀) (Φ : J → (Fin k → Fin 2) → L)
    (j : Bool × J) (u : Fin k → Fin 2) :
    let Ψ := doubleRow w₀ Φ (fun i => neroFlatMate bar (Φ i))
    (-1 : L)^(k/2) * bar (Ψ j (neroFlatFlip u)) = Ψ j u := by
  intro Ψ
  have inv : neroFlatFlip (neroFlatFlip u) = u := neroFlatFlip.left_inv u
  have sq : (-1 : L)^(k/2) * (-1 : L)^(k/2) = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  rcases j with ⟨t,j⟩
  cases t <;> simp only [Ψ, doubleRow, neroFlatMate, inv, Bool.false_eq_true, if_false,
    if_true, map_div₀, map_sub, map_add, map_mul, map_pow, map_neg, map_one, map_ofNat,
    hb, hw, ← mul_div_assoc, mul_add, mul_sub, ← mul_assoc, sq, one_mul]
  all_goals ring

theorem firstComplexDescent (bar : L ≃+* L) (hb : ∀ x, bar (bar x) = x)
    (w₀ : L) (hw : bar w₀ = -w₀) (hn : w₀ ≠ 0)
    (basis : ∀ x : L, ∃ r s : ℚ, x = (r : L) + (s : L)*w₀)
    (a b : L) (Φ : J → (Fin k → Fin 2) → L) :
    let P : Matrix (Fin 2) (Fin 2) L := !![a,bar a;b,bar b]
    let Ψ := doubleRow w₀ Φ (fun i => neroFlatMate bar (Φ i))
    ∃ q : Bool × J → (Fin k → Fin 2) → ℚ, ∀ j r,
      (q j r : L) = ∑ u, P.det^(k/2) * Ψ j u * tensorMatrix k P⁻¹ u r := by
  intro P Ψ
  have fixed (x : L) (hx : bar x = x) : ∃ q : ℚ, (q : L) = x := by
    obtain ⟨r,s,hs⟩ := basis x
    refine ⟨r,?_⟩
    rw [hs,map_add,map_mul,map_ratCast,map_ratCast,hw] at hx
    rw [hs]
    linear_combination hx / 2
  obtain ⟨hd,h₀,h₁⟩ := exceptionFourBettiRows bar hb a b
  have conj (u r : Fin k → Fin 2) :
      bar (tensorMatrix k P⁻¹ u r) = tensorMatrix k P⁻¹ (neroFlatFlip u) r := by
    simp only [tensorMatrix, Matrix.of_apply, map_prod]
    refine prod_congr rfl fun i _ => ?_
    change bar (P⁻¹ (u i) (r i)) = P⁻¹ (1-u i) (r i)
    generalize u i = z
    fin_cases z
    · exact h₀ _
    · exact h₁ _
  have each (j : Bool × J) (r : Fin k → Fin 2) :
      ∃ q : ℚ, (q : L) = ∑ u, P.det^(k/2) * Ψ j u * tensorMatrix k P⁻¹ u r := by
    apply fixed
    rw [map_sum, ← Equiv.sum_comp neroFlatFlip]
    refine sum_congr rfl fun u _ => ?_
    have inv : neroFlatFlip (neroFlatFlip u) = u := neroFlatFlip.left_inv u
    have hh : bar P.det = -P.det := hd
    rw [map_mul,map_mul,map_pow,hh,conj,inv,neg_eq_neg_one_mul,mul_pow]
    have hf : (-1 : L)^(k/2) * bar (Ψ j (neroFlatFlip u)) = Ψ j u :=
      firstComplexFixed bar hb w₀ hw Φ j u
    rw [mul_comm ((-1 : L)^(k/2)), mul_assoc (P.det^(k/2)), hf]
  choose q hq using each
  exact ⟨q,hq⟩

end Q484.Crystal.NeroFirstCopy
