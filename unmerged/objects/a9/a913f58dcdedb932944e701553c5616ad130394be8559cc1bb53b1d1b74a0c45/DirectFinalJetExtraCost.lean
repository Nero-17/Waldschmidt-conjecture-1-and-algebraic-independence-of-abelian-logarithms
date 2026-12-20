import Q484.SignedFull.DirectFinalJetScalarBound
import Q484.SignedFull.DirectFinalJetExtraFee
import Q484.SignedFull.DirectFinalJetTorusBound
namespace Q484.Signed.Direct
open Q484.Crystal Q484.JointCrystal MvPolynomial
variable {I J S F K : Type} [Field F] [NormedField K] [IsUltrametricDist K] [Fintype J] [Fintype (Col I J)]
    [DecidableEq (Col I J)] {n : ℕ}
    (curve : I → S) (u₀ : S) (n₀ : ℕ) (row col : J → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J S) F)
    (e : Fin n ≃ Col I J) (a : J → ℤ)

theorem finalJetExtra_cost (x : F) (r : ℕ) (ρ : J → Fˣ) (k : Fin n → ℕ)
    (σ : F →+* K) (m : MarkIndex I J → K) (B : S → Matrix (Fin 2) (Fin 2) K)
    {W D : ℝ} {M : ℕ} (hρ : ∀ t, ‖σ (ρ t : F)‖ = 1)
    (hw : ∀ i, ‖eval₂Hom σ (manyEntries m B)
      (finalJetTorusWeight curve u₀ n₀ row col χ q₀ e a i)‖ ≤ W)
    (hd : ∀ r : ℕ, r ≤ M → ‖(r.factorial : K)⁻¹‖ ≤ D^r) (hk : (∑ i, k i) ≤ M) :
    ‖eval₂Hom σ (manyEntries m B)
      (finalJetExtra e x r (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e a ρ) k)‖ ≤
      (max 1 ‖σ x‖)^r * (max 1 W * max 1 D)^M := by
  refine finalJetExtra_fee (L := M+1) σ (manyEntries m B) e (fun _ : Unit => x)
    (fun _ => r) (fun _ => finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e a ρ)
    (fun _ _ _ => finalScalarSeries_bound _ _ _ _) ?_ () k (Nat.lt_succ_of_le hk)
  intro _ i hi
  exact finalJetTorusPolynomial_eval_bound curve u₀ n₀ row col χ q₀ e a ρ i σ m B
    hρ hw hd (Nat.le_of_lt_succ hi)

#print axioms finalJetExtra_cost
end Q484.Signed.Direct
