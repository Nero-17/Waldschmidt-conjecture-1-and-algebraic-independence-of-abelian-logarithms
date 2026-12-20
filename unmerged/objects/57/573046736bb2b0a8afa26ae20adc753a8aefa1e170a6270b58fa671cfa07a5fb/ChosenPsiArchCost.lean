import Q484.HeightFull.ChosenPsiBounds
import Q484.HeightFull.JetArchValue
namespace Q484.HeightGrid
open Q484.Mixed Q484.Readout Q484.PositiveSection Q484.Crystal MvPolynomial Q484.Smooth
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {F A I J : Type} [Field F] [Fintype A] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (row col : J → I)
    (W : Col I J → A → MvPolynomial A F)

    (x : A → F) {T : Type} (terms : ℕ → Finset T) (q : ℕ → T → MvPolynomial A F)
    (index : ∀ h, T → Fin h → MarkParam I J) (c : I → F) (cut : ℕ) (k : Fin d → ℕ)


open NumberField

theorem chosenPsiArchCost [NumberField F] (v : InfinitePlace F) (N D E : ℕ)
    (H G X₀ B : ℝ) (hk : (∑ i,k i) ≤ N)
    (hd : ∀ h ≤ cut, ∀ t ∈ terms h, (q h t).totalDegree ≤ D)
    (he : ∀ i j, (W i j).totalDegree ≤ E)
    (hq : ∀ (ψ : F →+* ℂ) h, h ≤ cut → ∀ t ∈ terms h, ∀ m, ‖ψ ((q h t).coeff m)‖ ≤ Real.exp H)
    (hw : ∀ (ψ : F →+* ℂ) i j m, ‖ψ ((W i j).coeff m)‖ ≤ Real.exp G)
    (hG : 0 ≤ G) (hx₀ : 0 ≤ X₀)
    (hx : ∀ i, ‖v.embedding (x i)‖ ≤ Real.exp X₀)
    (hB : 1 ≤ B) (hc : ∀ i, ‖v.embedding (c i)‖ ≤ B)
    (m : MarkParam I J →₀ ℕ) :
    let L := H + Real.log (((D:ℝ)+1)^Fintype.card A) +
      N * (G + Real.log ((((Fintype.card A:ℝ)+1)*((E:ℝ)+1)^Fintype.card A) *
        (((D+N*E:ℕ):ℝ)+1)))
    let M := Real.exp (max 0 L + X₀ * (D+N*E:ℕ) + Real.log ((((D+N*E:ℕ):ℝ)+1)^Fintype.card A))
    ‖v.embedding ((jetCut ((chosenPsiSeries e row col W x terms q index k).layer c) cut).coeff m)‖ ≤
      ∑ h ∈ Finset.range (cut+1), ∑ _t ∈ terms h,
        ((d:ℝ)*d)^(∑ i,k i) * M * B^h := by
  intro L M
  refine chosenPsiArch e row col W x terms q index c cut k v.embedding (fun _ _ => M)
    hB hc (fun _ _ _ _ => (Real.exp_pos _).le) ?_ m
  intro h hh t ht b
  obtain ⟨deg, cap⟩ := zeroJetDerivativeArch (fun i => W (e i)) (fun _ : Unit => q h t)
    N D E H G (fun _ => hd h hh t ht) (fun i => he (e i))
    (fun ψ _ => hq ψ h hh t ht) (fun ψ i => hw ψ (e i)) hG
  rw [map_mul, norm_mul, map_inv₀, norm_inv, map_natCast, Complex.norm_natCast]
  refine (mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos _))).trans ?_
  exact zeroArchCap (fun _ : Unit => wordDeriv (fun i p => ∑ j, W (e i) j * pderiv j p) b (q h t))
    (D+N*E) (max 0 L) X₀ (fun _ => deg _ hk b ())
    (fun ψ _ a => (cap ψ _ hk b () a).trans (Real.exp_le_exp.mpr (le_max_right 0 L)))
    (le_max_left _ _) hx₀ v x hx _ (.inr ⟨(),rfl⟩)

#print axioms chosenPsiArchCost
end
end Q484.HeightGrid
