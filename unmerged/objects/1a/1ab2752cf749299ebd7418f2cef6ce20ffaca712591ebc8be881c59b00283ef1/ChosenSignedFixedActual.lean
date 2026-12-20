import Q484.HeightFull.ChosenSignedFixedFieldEnvelope
import Q484.HeightFull.ChosenSignedFixedWordMass
import Q484.HeightFull.ChosenSignedFixedWordHeight
namespace Q484.Signed.Direct
open Q484.Local Q484.Readout Q484.PositiveSection MvPolynomial NumberField Q484.Mixed
open Q484.HeightGrid Q484.Smooth Q484.Arch Q484.Crystal
variable {F I J₀ U Y : Type} [NormedField F] [NumberField F] [DecidableEq (Col I J₀)]
    [DecidableEq Y] {n : ℕ}
set_option maxHeartbeats 1600000
theorem finalJetFixed_actual_cost (re : Fin n ≃ Col I J₀) (c : Fin 2 → F)
    (f : U → MvPolynomial (Fin 2 × Fin 3) F) (z : Y → Fin 2 × Fin 3 → F)
    (J d : ℕ) (H R A B M : ℝ) {den : ℕ} (hden : den ≠ 0)
    (hc : ∀ j, ∃ w : 𝓞 F, (den:F)*c j = algebraMap (𝓞 F) F w)
    (hB : ∀ σ : F →ₐ[ℚ] ℂ, ∀ j, ‖σ (c j)‖ ≤ B)
    (hd : ∀ u, (f u).totalDegree ≤ d)
    (hf : jointEnvelope (K := F) (fun a => ∃ u m, (f u).coeff m = a) H)
    (hz : jointEnvelope (K := F) (fun a => ∃ y i, z y i = a) R)
    (ha : ∀ (σ : F →ₐ[ℚ] ℂ) u, nodeMass σ 1 (f u) ≤ A)
    (hm : ∀ (σ : F →ₐ[ℚ] ℂ) y i, ‖σ (z y i)‖ ≤ M) :
    let fixed := fun u y => aeval (finalJetFixedFamily re (z y) c) (f u)
    let coeffs := fun u y (k : Fin n → ℕ) =>
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k) (fixed u y)
    (∀ (σ : F →ₐ[ℚ] ℂ) u y (k : Fin n → ℕ), (∑ i, k i) ≤ J →
      ‖σ (coeffs u y k)‖ ≤ (((n:ℝ)+1)*(1+Fintype.card (Fin 2 × Fin 3) * (6+B) *
        ((d+J*2:ℕ):ℝ)))^J * A * (max M 1)^(d+J*2)) ∧
    ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ normalizedLogNorm D ≤
      zeroWordHeight (Fin 2 × Fin 3) n J d 2 H (Real.log den + Real.log (max 1 (7+B))) +
      R * ↑(d + J*2) + Real.log (((↑(d + J*2) : ℝ) + 1)^Fintype.card (Fin 2 × Fin 3)) ∧
      ∀ u i j, IdealClears D (productJet J (coeffs u) i j) := by
  intro fixed coeffs
  have eq (u : U) (y : Y) (k : Fin n → ℕ) : coeffs u y k =
      algebraicJet (fun i => zeroWordD (finalJetFixedField re c) i) (aeval (z y)) (f u) k :=
    finalJetFixedFamily_algebraicJet re (z y) c (f u) k
  constructor
  · intro σ u y k hk
    rw [eq]
    have hb := (norm_nonneg _).trans (hB σ 0)
    exact signed_fixed_word_mass σ (finalJetFixedField re c) (f u) (z y) J d A (6+B) M
      (hd u) (finalJetFixedField_degree re c) (by positivity) (ha σ u)
      (finalJetFixedField_mass_sharp σ re c (hB σ)) (hm σ y) k hk
  · obtain ⟨D,hD,hprice,clear⟩ := (signed_fixed_word_height (finalJetFixedField re c) f z J d H _ R
      hd (finalJetFixedField_degree re c) hf (finalJetFixedField_envelope re c hden hc hB) hz).ideal
    refine ⟨D,hD,hprice,?_⟩
    intro u i j
    simp only [productJet, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk]
    have aux (p : Prop) [Decidable p] :
        IdealClears D (if p then coeffs u j.2 (i.1.val-j.1.val) else 0) := by
      split
      · rw [eq]
        exact clear _ ⟨j.2,u,i.1.val-j.1.val,(Finset.sum_le_sum (fun t _ =>
          Nat.sub_le (i.1.val t) (j.1.val t))).trans ((Nat.le_succ _).trans i.1.property),rfl⟩
      · exact fun _ _ => ⟨0,by simp⟩
    exact aux _
#print axioms finalJetFixed_actual_cost
end Q484.Signed.Direct
