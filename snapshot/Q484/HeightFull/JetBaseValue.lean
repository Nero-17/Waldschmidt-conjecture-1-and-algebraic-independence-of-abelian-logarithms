import Q484.HeightFull.JetArchValue
import Q484.HeightFull.OrbitBaseJet

namespace Q484.HeightFull
open Q484.Height Q484.Mixed Q484.PositiveSection Q484.Readout MvPolynomial
open scoped Classical
set_option maxHeartbeats 2500000

variable {F L I U : Type} [Field L] [Field F] [Fintype I] {n : ℕ}

private theorem jetPartial_map (φ : L →+* F) (j : I) (P : MvPolynomial I L) :
    MvPolynomial.map φ (pderiv j P) = pderiv j (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | mul_X P i h =>
    by_cases hi : i = j
    · subst i
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul,
        MvPolynomial.map_X, pderiv_X_self, map_one, h]
    · simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul,
        MvPolynomial.map_X, pderiv_X_of_ne hi, map_zero, h]

private theorem jetWord_map (φ : L →+* F) (W : Fin n → I → MvPolynomial I L)
    {m : ℕ} (a : Fin m → Fin n) (P : MvPolynomial I L) :
    MvPolynomial.map φ (wordDeriv (fun i p => ∑ j, W i j * pderiv j p) a P) =
      wordDeriv (fun i p => ∑ j, MvPolynomial.map φ (W i j) * pderiv j p) a
        (MvPolynomial.map φ P) := by
  induction m generalizing P with
  | zero => rfl
  | succ m ih =>
    rw [wordDeriv, wordDeriv, ih]
    simp only [map_sum, map_mul, jetPartial_map]

theorem mixedJetPoly_map (φ : L →+* F) (W : Fin n → I → MvPolynomial I L)
    (q : U → MvPolynomial I L) (u : U) (k : Fin n → ℕ) :
    MvPolynomial.map φ (mixedJetPoly W q u k) =
      mixedJetPoly (fun i j => MvPolynomial.map φ (W i j))
        (fun v => MvPolynomial.map φ (q v)) u k := by
  unfold mixedJetPoly zeroWordSum wordCoefficient
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  split
  · simp only [map_mul, MvPolynomial.map_C, map_inv₀, map_natCast, jetWord_map]
  · exact map_zero _

theorem orbitBaseJet_mixed [Algebra L F] {T P : Type} [Fintype T] [Fintype P]
    (denom : T → P) (point : T → P → F) (W : Fin n → T × P → MvPolynomial (T × P) L)
    (q : U → MvPolynomial (T × P) L) (u : U) (k : Fin n → ℕ) :
    orbitBaseJet denom point (mixedJetPoly W q u k) =
      eval (fun j : T × P => point j.1 j.2 / point j.1 (denom j.1))
        (mixedJetPoly (fun i j => MvPolynomial.map (algebraMap L F) (W i j))
          (fun v => MvPolynomial.map (algebraMap L F) (q v)) u k) := by
  rw [← mixedJetPoly_map, eval_map]
  rfl

#print axioms mixedJetPoly_map
#print axioms orbitBaseJet_mixed
end Q484.HeightFull
