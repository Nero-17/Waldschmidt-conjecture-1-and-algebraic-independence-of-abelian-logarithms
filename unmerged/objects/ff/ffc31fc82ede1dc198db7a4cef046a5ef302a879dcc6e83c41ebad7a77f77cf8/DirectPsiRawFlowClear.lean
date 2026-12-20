import Q484.SignedFull.DirectPsiRawJetClear
import Q484.Readout.IdealPolynomial

namespace Q484.Signed.Direct
open Q484.Local Q484.Readout Q484.Smooth Q484.HeightGrid NumberField MvPolynomial
open scoped Classical NumberField
variable {V F K R : Type} [Field F] [NumberField F] [Field K] [CommRing R] [Algebra K R]
    [Algebra K F] {d b E J : ℕ} {Q I B : Ideal (𝓞 F)}

theorem psiRawFlowWord (x : V → R) (D : Fin d → Derivation K R R)
    (W : Fin d → V → MvPolynomial V K) (hw : ∀ i j, aeval x (W i j) = D i (x j))
    (ev : R →+* F) (he : ∀ z : K, ev (algebraMap K R z) = algebraMap K F z)
    (hb : ∀ i j, (W i j).totalDegree ≤ b)
    (hc : ∀ i j m, IdealClears B (algebraMap K F ((W i j).coeff m)))
    (hx : ∀ i, IdealClears I (ev (x i))) (j : V) {n : ℕ} (a : Fin n → Fin d) :
    IdealClears (I*(I^b*B)^n) (ev (wordDeriv (fun i => D i) a (x j))) := by
  have step : ∀ i j, IdealFlow (K:=K) x ev I (D i (x j)) (I*(I^b*B)) := by
    intro i l
    exact idealFlow_generator_deriv x ev I B (D i) l (W i l) (hw i l) b
      ((hb i l).trans (Nat.le_succ b)) (fun m _ => by rw [he]; exact hc i l m)
  exact ((IdealFlow.gen (K:=K) (X:=x) (ev:=ev) (I:=I) j).word D step a).eval hx

theorem psiRawFlowClear (x : V → R) (D : Fin d → Derivation K R R)
    (W : Fin d → V → MvPolynomial V K) (hw : ∀ i j, aeval x (W i j) = D i (x j))
    (ev : R →+* F) (he : ∀ z : K, ev (algebraMap K R z) = algebraMap K F z)
    (hb : ∀ i j, (W i j).totalDegree ≤ b)
    (hc : ∀ i j m, IdealClears B (algebraMap K F ((W i j).coeff m)))
    (hx : ∀ i, IdealClears I (ev (x i))) (p : MvPolynomial V F)
    (hd : p.totalDegree ≤ E) (hp : gridIdealClear Q p) (k : Fin d → ℕ) (hk : (∑ j,k j) ≤ J) :
    IdealClears (Q*(I^E*(I^b*B)^J*factorialIdeal J))
      (letterCoeff p (fun i => algebraicJet (fun l => D l) ev (x i)) k) :=
  psiRawJetClear p _ hd hp (fun i => algebraicJet_clears_direct _ _ _
    (fun _ _ a => psiRawFlowWord x D W hw ev he hb hc hx i a)) k hk

theorem psiRawFlowDen (Q I B : Ideal (𝓞 F)) (b E J : ℕ) :
    Q*(I^E*(I^b*B)^J*factorialIdeal J) = (Q*B^J*factorialIdeal J)*I^(E+b*J) := by
  rw [mul_pow,pow_add,pow_mul]
  rw [← mul_assoc (I^E),mul_comm (I^E * (I^b)^J) (B^J),mul_right_comm (B^J),← mul_assoc Q,← mul_assoc Q]

theorem psiRawFlowOrd (v : FinitePlace F) (Q I L B : Ideal (𝓞 F)) (b E J : ℕ)
    (h : emultiplicity v.maximalIdeal.asIdeal I ≤ emultiplicity v.maximalIdeal.asIdeal L)
    (n : ℕ) (hn : Q*(I^E*(I^b*B)^J*factorialIdeal J) ≤ v.maximalIdeal.asIdeal ^ n) :
    Q*(L^E*(L^b*B)^J*factorialIdeal J) ≤ v.maximalIdeal.asIdeal ^ n := by
  rw [psiRawFlowDen] at hn ⊢
  exact psiRawOrd v _ _ _ _ h n hn

theorem psiRawFlowPrice (b E J : ℕ) (hq : Q ≠ ⊥) (hi : I ≠ ⊥) (hb : B ≠ ⊥) :
    let A := Q*(I^E*(I^b*B)^J*factorialIdeal J)
    A ≠ ⊥ ∧ normalizedLogNorm A = normalizedLogNorm Q +
      ((E:ℝ)+b*J)*normalizedLogNorm I + J*normalizedLogNorm B + Real.log (J.factorial:ℝ) := by
  intro A
  have hf : factorialIdeal (F:=F) J ≠ ⊥ := natCast_span_ne_bot (Nat.factorial_pos J)
  obtain ⟨h₁,e₁⟩ := psiRawPrice Q B J hq hb
  obtain ⟨h₂,e₂⟩ := psiRawPrice _ _ 1 h₁ hf
  rw [pow_one] at h₂ e₂
  obtain ⟨h₃,e₃⟩ := psiRawPrice _ _ (E+b*J) h₂ hi
  unfold A
  rw [psiRawFlowDen]
  refine ⟨h₃,?_⟩
  rw [e₃,e₂,e₁,factorialIdeal,normalizedLogNorm_natCast,Nat.cast_add,Nat.cast_mul]
  ring

#print axioms psiRawFlowWord
#print axioms psiRawFlowClear
#print axioms psiRawFlowOrd
#print axioms psiRawFlowPrice
end Q484.Signed.Direct

