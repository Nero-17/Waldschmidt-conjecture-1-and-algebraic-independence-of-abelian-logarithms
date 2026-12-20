import Q484.SignedFull.DirectPsiRawClear
import Q484.Readout.WordDenominator
import Q484.Readout.JetLogCost

namespace Q484.Signed.Direct
open Q484.Local Q484.Readout Q484.Smooth Q484.HeightGrid NumberField MvPolynomial
open scoped Classical NumberField
variable {V F : Type} [Field F] [NumberField F] {d : ℕ}
    {Q I L : Ideal (𝓞 F)}

theorem psiRawJetClear (p : MvPolynomial V F) (raw : V → (Fin d → ℕ) → F)
    {E J : ℕ} (hd : p.totalDegree ≤ E) (hp : gridIdealClear Q p)
    (ha : ∀ i, JetClears I L 1 J (raw i))
    (k : Fin d → ℕ) (hk : (∑ j, k j) ≤ J) :
    IdealClears (Q*(I^E*L^J*factorialIdeal J)) (letterCoeff p raw k) := by
  have pow (i : V) (n : ℕ) : JetClears I L n J (letterPower (raw i) n) := by
    induction n with
    | zero => exact JetClears.one I L J
    | succ n ih => exact ih.mul (ha i)
  have prod (m : V →₀ ℕ) (s : List V) :
      JetClears I L (s.map fun i => m i).sum J (letterProduct raw m s) := by
    induction s with
    | nil => exact JetClears.one I L J
    | cons i s ih =>
      rw [List.map_cons,List.sum_cons,letterProduct]
      exact (pow i _).mul ih
  unfold letterCoeff
  refine IdealClears.sum fun m hm => (hp m).mul ?_
  have h := prod m m.support.toList k hk
  have he : (m.support.toList.map fun i => m i).sum = ∑ i ∈ m.support, m i := by simp
  rw [he] at h
  exact h.restrict (Ideal.mul_mono (Ideal.mul_mono
    (Ideal.pow_le_pow_right ((le_totalDegree hm).trans hd)) (Ideal.pow_le_pow_right hk))
    (factorialIdeal_anti hk))

theorem psiRawJetPrice (bits E J : ℕ) (hi : I ≠ ⊥) :
    let D := Ideal.span {((2:𝓞 F)^bits)} * (I^(E+J)*factorialIdeal J)
    D ≠ ⊥ ∧ normalizedLogNorm D =
      bits*Real.log 2 + ((E:ℝ)+J)*normalizedLogNorm I + Real.log (J.factorial:ℝ) := by
  intro D
  constructor
  · simpa [D,pow_add] using actualGridLetter_ne_bot hi bits E 1 1 J (by decide)
  · simpa [D,pow_add] using actualGridLetter_logNorm hi bits E 1 1 J (by decide)

theorem psiRawJetOrd (v : FinitePlace F) (Q I L : Ideal (𝓞 F)) (E J : ℕ)
    (h : emultiplicity v.maximalIdeal.asIdeal I ≤ emultiplicity v.maximalIdeal.asIdeal L)
    (n : ℕ) (hn : Q*(I^(E+J)*factorialIdeal J) ≤ v.maximalIdeal.asIdeal ^ n) :
    Q*(L^(E+J)*factorialIdeal J) ≤ v.maximalIdeal.asIdeal ^ n := by
  simpa only [mul_assoc,mul_left_comm,mul_comm] using
    psiRawOrd v (Q*factorialIdeal J) I L (E+J) h n (by
      simpa only [mul_assoc,mul_left_comm,mul_comm] using hn)

#print axioms psiRawJetClear
#print axioms psiRawJetPrice
#print axioms psiRawJetOrd
end Q484.Signed.Direct
