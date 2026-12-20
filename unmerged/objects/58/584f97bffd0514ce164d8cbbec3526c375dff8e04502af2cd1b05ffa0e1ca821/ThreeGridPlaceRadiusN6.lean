import Q484.MixedSlots.ThreeGridPlaceGaussN6
import Q484.Local.GeneratedRadius
import Q484.Local.ChartStable

namespace Q484.ChartPhysical
open Q484.Local
set_option maxHeartbeats 2400000

theorem threeGridPlaceRadiusN6 {F K R L I : Type} [NormedField F] [Field K]
    [CommRing R] [Algebra F R] [Fintype I] [NontriviallyNormedField L] [CompleteSpace L]
    [Fact (Nat.Prime 3)] [NormedAlgebra ℚ_[3] L]
    (X : I → R) (w : I → ℝ) (hw : ∀ i, 0 < w i)
    (gen : ∀ f : R, ∃ P : MvPolynomial I F, MvPolynomial.aeval X P = f)
    (D : R →+ R) (constants : ∀ a : F, D (algebraMap F R a) = 0)
    (leib : ∀ a b, D (a * b) = D a * b + a * D b)
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖) :
    ∃ (B : ℝ) (s : R → ℝ), 0 < B ∧ 0 < 1 / (B * 3 + 1) ∧
      (∀ x, s (D x) ≤ s x * B) ∧
      (∀ x r, ChartBound (K := F) X w x r → s x ≤ r) ∧
      ∀ (σ : K →+* L) (σ₁ : R →+* K),
      (∀ c : F, ‖σ (σ₁ (algebraMap F R c))‖ ≤ ‖c‖) →
      (∀ i, ‖σ (σ₁ (X i))‖ ≤ w i) →
      (∀ x, ‖σ (σ₁ x)‖ ≤ s x) ∧
      ∀ (f : R) (scale : ℝ), ChartBound (K := F) X w f ((2:ℝ)^scale) →
      (∀ n : ℕ, ‖σ (σ₁ (D^[n] f)) * (n.factorial : L)⁻¹‖ * (1 / (B * 3 + 1)) ^ n ≤
        (2 : ℝ)^scale) ∧
      ∀ t : L, ‖t‖ < 1 / (B * 3 + 1) →
        Summable (fun n : ℕ => ‖σ (σ₁ (D^[n] f)) * (n.factorial : L)⁻¹ * t ^ n‖) := by
  obtain ⟨b,hb,hx⟩ := generatedDerivativeBound X w hw gen D
  let B := b + 1
  have hB : 0 < B := by unfold B; positivity
  have dx (i : I) : ChartBound (K := F) X w (D (X i)) (w i * B) :=
    (hx i).enlarge (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (hw i).le)
  let S (x : R) := {r : ℝ | ChartBound (K := F) X w x r}
  let s (x : R) := sInf (S x)
  have ne (x : R) : (S x).Nonempty := by
    obtain ⟨P,hP⟩ := gen x
    rw [← hP]
    exact generatedChartBound X w P
  have low (x : R) : BddBelow (S x) :=
    ⟨0,fun _ hr => chartBound_nonneg (fun i => (hw i).le) hr⟩
  have upper (x : R) (r : ℝ) (hr : ChartBound (K := F) X w x r) :
      s x ≤ r := csInf_le (low x) hr
  have step (x : R) : s (D x) ≤ s x * B := by
    apply (div_le_iff₀ hB).mp
    apply le_csInf (ne x)
    intro r hr
    exact (div_le_iff₀ hB).mpr (upper _ _ (chartBound_deriv D constants leib hB.le dx hr))
  refine ⟨B,s,hB,by positivity,step,upper,?_⟩
  intro σ σ₁ hc hi
  have bound (x : R) : ‖σ (σ₁ x)‖ ≤ s x := by
    apply le_csInf (ne x)
    intro r hr
    change ChartBound (K := F) X w x r at hr
    induction hr with
    | scalar a => exact hc a
    | gen i => exact hi i
    | add _ _ ih jh =>
      rw [map_add,map_add]
      exact (ultra _ _).trans (max_le_max ih jh)
    | mul _ _ ih jh =>
      rw [map_mul,map_mul,norm_mul]
      exact mul_le_mul ih jh (norm_nonneg _) ((norm_nonneg _).trans ih)
    | enlarge _ h ih => exact ih.trans h
  refine ⟨bound,?_⟩
  intro f scale hf
  have hg := threeGridGaussN6 σ σ₁ D f s hB.le (upper _ _ hf) bound step
  exact ⟨hg,fun t ht => chartAbsolute _ t ht hg⟩
#print axioms threeGridPlaceRadiusN6
end Q484.ChartPhysical
