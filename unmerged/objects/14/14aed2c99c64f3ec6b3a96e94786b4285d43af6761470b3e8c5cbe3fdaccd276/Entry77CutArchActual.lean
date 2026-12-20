import Q484.Katz.Entry77CutArch
import Q484.Katz.Entry77ArchCoeffs
import Q484.Katz.Entry77ArchTruncation
namespace Q484.Katz
open PowerSeries Q484.CrystalFull
set_option maxHeartbeats 2100000
variable {σ F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K]
  [IsUltrametricDist K] {φ : F →+* K} {A B : Polynomial F}
  {h : (A^3-27*B^2).eval 0 ≠ 0} {u : F}
private theorem cutCoeff (p : Polynomial K) (n : ℕ) :
    coeff n (Polynomial.aeval (X : PowerSeries K) p) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,Polynomial.coeff_add]
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,Polynomial.aeval_C,map_pow,Polynomial.aeval_X]
    change coeff n (C a * X^m) = _
    by_cases e : m = n <;> simp [coeff_C_mul,coeff_X_pow,Polynomial.coeff_C_mul,e,Ne.symm]


theorem entry77CutArch (a : JetFrameData σ K (φ u))
    (ode : let r := jetStandardBase (σ:=σ) φ A B h
           a.L.map PowerSeries.derivative = !![r.α,r.β;-r.k,-r.α] * a.L)
    (ψ : F →+* ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n i j (y : F), φ y = entry77Cut a.L (φ u) n i j →
      Real.log (max 1 ‖ψ y‖) ≤ C*n := by
  obtain ⟨z,hz⟩ := entry77ArchCoeffs (h:=h) a ode
  obtain ⟨Δ,P,hΔ,hP⟩ := entry77CutClear (h:=h) a ode
  let Q := 1-Δ
  have hq : Q.coeff 0 = 0 := by simp [Q,Polynomial.coeff_zero_eq_eval_zero,hΔ]
  have init (i j) : z 0 i j = (1 : Matrix (Fin 2) (Fin 2) F) i j := by
    apply φ.injective
    rw [hz,coeff_zero_eq_constantCoeff]
    have e : constantCoeff (a.L i j) = (1 : Matrix (Fin 2) (Fin 2) K) i j :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M i j) a.init
    rw [e,Matrix.one_apply,Matrix.one_apply]
    split <;> simp
  have eq (i j) : derivative (a.L i j) =
      (∑ l, Polynomial.aeval (X : PowerSeries K) ((P i l).map φ) * a.L l j) +
      Polynomial.aeval (X : PowerSeries K) (Q.map φ) * derivative (a.L i j) := by
    unfold Q; rw [← hP,Polynomial.map_sub,Polynomial.map_one,map_sub,map_one]; ring
  obtain ⟨D,hD⟩ := entry77ArchRec ψ z P Q init hq (by
    intro n i j
    apply φ.injective
    have he := congrArg (coeff n) (eq i j)
    simp only [coeff_derivative,map_add,map_sum,coeff_mul,cutCoeff,Polynomial.coeff_map] at he
    simp only [map_mul,map_add,map_sum,map_natCast,map_one,hz]
    exact he)
  refine ⟨1 + |D| * ‖ψ u‖,by positivity,?_⟩
  intro n i j y hy
  have ey : y = ∑ m ∈ Finset.range n, z m i j * u^m := by
    apply φ.injective
    simp only [hy,entry77Cut,map_sum,map_mul,map_pow,hz]
  rw [ey]
  exact entry77ArchTruncationLog ψ (fun m => z m i j) u D (fun m => hD m i j) n
#print axioms entry77CutArch
end Q484.Katz

