import Q484Recovery142Cond
import N17HPInnerHJetMatch

namespace Q484.Native1421
open Q484.HeightGrid MvPolynomial
noncomputable section
variable {K : Type} [NormedField K] [CharZero K]

/- Q484Recovery142 条件支援。回接声明为 hpZ_curve_descent 的迭代保理想部分。
   ① U,V,B,g₂ 与 jet 须由原扭点的局部坐标及其导数构造，供 n17HPJetEval 调用。
   ② g₃ 和 onCurve 须由同一扭点在原模型上的方程给出，供下方求值消去 F。
   ③ P 和 rep 由原 X 坐标代表及其模曲线方程的等式给出，供 descent 调用。
   ④ 回接 Q484Recovery146 的 hpInner146 第 n+2 项，在 n17HPInnerHJetMatch
      的对应系数位置以本结论替换代表。原件到位后须实代上述参数并复验。 -/
theorem n17HPJetCurveRepresentative {U V B : ℕ → K} (g₂ g₃ : K)
    (jet : HJet U V B g₂) (P : MvPolynomial (Fin 3) K) :
    let w := ![U 0,V 0,B 0]
    let F : MvPolynomial (Fin 3) K := X 1 ^ 2 - 4 * X 0 ^ 3 + C g₂ * X 0 + C g₃
    eval w F = 0 → P - X 0 ∈ Ideal.span {F} →
      (∀ n : ℕ, eval w ((hpZ g₂)^[n] P) = U n) ∧
      ∀ n : ℕ, eval w (((Nat.factorial (n+2) : K)⁻¹) • (-((hpZ g₂)^[n] P))) =
        eval w (hpInner146 g₂ (n+2)) ∧
        eval w (hpInner146 g₂ (n+2)) = PowerSeries.coeff (n+2) (hJetKernel U (B 0)) := by
  intro w F onCurve rep
  have descent := (hpZ_curve_descent g₂ g₃).2
  have base (n : ℕ) : eval w (hpXDeriv g₂ n) = U n := n17HPJetEval g₂ jet n
  have value (n : ℕ) : eval w ((hpZ g₂)^[n] P) = U n := by
    obtain ⟨R,hR⟩ := Ideal.mem_span_singleton.mp (descent n P (X 0) rep)
    change (hpZ g₂)^[n] P - (hpZ g₂)^[n] (X 0) = F * R at hR
    have eq := congrArg (eval w) hR
    rw [map_sub, map_mul, onCurve, zero_mul, ← hpXDeriv_iter, base] at eq
    exact sub_eq_zero.mp eq
  refine ⟨value,fun n => ?_⟩
  constructor
  · simp only [hpInner146, MvPolynomial.smul_eq_C_mul, map_mul, eval_C,
      map_neg, value, base]
  · rw [hJetKernel, PowerSeries.coeff_mk]
    simp only [hpInner146, MvPolynomial.smul_eq_C_mul, map_mul, eval_C,
      map_neg, base, div_eq_mul_inv]
    ring

#print axioms n17HPJetCurveRepresentative
end
end Q484.Native1421
