import Q484.MixedSlots.ThreeGridPlaceSeriesN6
import Q484.MixedSlots.ThreeGridPlaceTailN6
import Q484.Local.Factorial
import Q484.Local.AnalyticSeries
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth Q484.Arch Q484.Mixed MvPolynomial Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 3200000

theorem threeGridGaussN6 {R K L : Type*} [CommRing R] [Field K] [NontriviallyNormedField L]
    [Fact (Nat.Prime 3)] [NormedAlgebra ℚ_[3] L]
    (σ : K →+* L) (σ₁ : R →+* K) (D : R → R) (f : R) (s : R → ℝ)
    {scale B : ℝ} (hb : 0 ≤ B) (hs : s f ≤ (2 : ℝ)^scale)
    (ev : ∀ x, ‖σ (σ₁ x)‖ ≤ s x) (step : ∀ x, s (D x) ≤ s x * B) :
    ∀ n : ℕ, ‖σ (σ₁ (D^[n] f)) * (n.factorial : L)⁻¹‖ * (1 / (B * 3 + 1)) ^ n ≤
      (2 : ℝ)^scale := by
  have growth (n : ℕ) : s (D^[n] f) ≤ (2 : ℝ)^scale * B ^ n := by
    induction n with
    | zero => simpa using hs
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ,← mul_assoc]
      exact (step _).trans (mul_le_mul_of_nonneg_right ih hb)
  apply degreeGaussBound (fun n => σ (σ₁ (D^[n] f)) * (n.factorial : L)⁻¹)
    (B := B*3) (by positivity) (by positivity) (by positivity)
  · rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    exact le_add_of_nonneg_right zero_le_one
  intro n
  rw [norm_mul,mul_pow,← mul_assoc]
  have fac := local_inverse_factorial_le 3 L n
  norm_num only [Nat.cast_ofNat] at fac
  exact mul_le_mul ((ev _).trans (growth n)) fac (norm_nonneg _) (by positivity)

variable {d N : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)
theorem threeGridPlaceGaussN6 {F K E V ι : Type} [Field F] [Field K] [Field E] [Algebra F K]
    (J : ℕ) [Algebra F ℂ]
    (values : G → ι → K) (P : (Fin d → ℕ) → MvPolynomial V (MvPolynomial ι F))
    (σ₀ : K →ₐ[F] ℂ) (U : (K ≃ₐ[F] K) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (c : (Fin d → Fin N) → ι → ℂ)
    (read : ∀ (φ : K →ₐ[F] ℂ) (g : K ≃ₐ[F] K), (∀ z, σ₀ (g z) = φ z) →
      ∀ y i, φ (values y i) = c (residuePoint ((U g).val.mulVec y.toAdd)) i)
    (γ : K ≃ₐ[F] K) (π : Equiv.Perm G)
    (hπ : ∀ y, (π y).toAdd = (U γ).val.mulVec y.toAdd) {L : Type} [NontriviallyNormedField L] [CompleteSpace L] [Fact (Nat.Prime 3)] [NormedAlgebra ℚ_[3] L] (σ : K →+* L)
    (u : F →+* E) (ρ : E →+* L) (Γ : V → E)
    (compat : ∀ a, ρ (u a) = σ (algebraMap F K a))
    (a : G → (Fin d → ℕ) → K) (bad : Finset G) (scale : ℝ)
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (t : L) (δ C r : ℝ) (ht : ‖t‖ < δ) (ratio : ‖t‖ / δ ≤ (2 : ℝ)^(-r))
    (hp : 0 ≤ scale) (hr : 0 < r) (budget : 41 ≤ r*C)
    {R : Type} [CommRing R] (B : ℝ) (hb : 0 ≤ B) (hd : δ = 1 / (B * 3 + 1))
    (series : ∀ y ∉ bad, ∀ j, (∑ k, j k) ≤ J →
      ∃ (σ₁ : R →+* K) (D : R → R) (f : R) (s : R → ℝ),
      s f ≤ (2 : ℝ)^scale ∧ (∀ x, ‖σ (σ₁ x)‖ ≤ s x) ∧ (∀ x, s (D x) ≤ s x * B) ∧
      eval₂Hom (eval₂Hom (ρ.comp u) (fun i => σ (γ (values y i))))
        (fun l => ρ (Γ l)) (P j) =
          ∑' n : ℕ, σ (σ₁ (D^[n] f)) * (n.factorial : L)⁻¹ * t ^ n ∧
      σ (a y j) = ∑ n ∈ Finset.range (⌈C * scale⌉₊ + 1),
        σ (σ₁ (D^[n] f)) * (n.factorial : L)⁻¹ * t ^ n) :
    let raw := productJet J (fun y j => MvPolynomial.map (eval₂Hom (algebraMap F K) (values y)) (P j))
    let sample := ((waveShear (productPerm d J π) raw).map (MvPolynomial.map σ)).map
      (eval (fun b => ρ (Γ b)))
    ∃ original : Matrix (JetIndex d J × G) (JetIndex d J × G) L,
      ((productJet J a).map σ - original).rank ≤ Fintype.card (JetIndex d J) * bad.card ∧
      ∀ i j, ‖(original - sample) i j‖ ≤ (2:ℝ)^(-40 * scale) := by
  apply threeGridPlaceTailN6 J values P σ₀ U c read γ π hπ σ u ρ Γ compat a bad scale
    ultra t δ C r ht ratio hp hr budget
  intro y hy j hj
  obtain ⟨σ₁,D,f,s,hs,ev,step,he,ha⟩ := series y hy j hj
  refine ⟨fun n => σ (σ₁ (D^[n] f)) * (n.factorial : L)⁻¹,he,?_,ha⟩
  rw [hd]
  exact threeGridGaussN6 σ σ₁ D f s hb hs ev step
#print axioms threeGridPlaceGaussN6

theorem threeGridPlaceFlowGaussN6 {F K E V ι : Type} [Field F] [Field K] [Field E] [Algebra F K]
    (J : ℕ) [Algebra F ℂ]
    (values : G → ι → K) (P : (Fin d → ℕ) → MvPolynomial V (MvPolynomial ι F))
    (σ₀ : K →ₐ[F] ℂ) (U : (K ≃ₐ[F] K) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (c : (Fin d → Fin N) → ι → ℂ)
    (read : ∀ (φ : K →ₐ[F] ℂ) (g : K ≃ₐ[F] K), (∀ z, σ₀ (g z) = φ z) →
      ∀ y i, φ (values y i) = c (residuePoint ((U g).val.mulVec y.toAdd)) i)
    (γ : K ≃ₐ[F] K) (π : Equiv.Perm G)
    (hπ : ∀ y, (π y).toAdd = (U γ).val.mulVec y.toAdd) {L : Type} [NontriviallyNormedField L] [CompleteSpace L] [Fact (Nat.Prime 3)] [NormedAlgebra ℚ_[3] L] (σ : K →+* L)
    (u : F →+* E) (ρ : E →+* L) (Γ : V → E)
    (compat : ∀ a, ρ (u a) = σ (algebraMap F K a))
    (a : G → (Fin d → ℕ) → K) (bad : Finset G) (scale : ℝ)
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (t₀ : K) (δ C r : ℝ) (ht : ‖σ t₀‖ < δ) (ratio : ‖σ t₀‖ / δ ≤ (2 : ℝ)^(-r))
    (hp : 0 ≤ scale) (hr : 0 < r) (budget : 41 ≤ r*C)
    {R : Type} [CommRing R] (B : ℝ) (hb : 0 ≤ B) (hd : δ = 1 / (B * 3 + 1))

    (flowData : ∀ y ∉ bad, ∀ j, (∑ k, j k) ≤ J →
      ∃ (base : F →+* R) (coord : ι → R) (mark : V → R)
        (σ₁ : R →+* K) (D : R → R) (s : R → ℝ) (ev : L → R →+* L),
      let f := eval₂Hom (eval₂Hom base coord) mark (P j)
      s f ≤ (2 : ℝ)^scale ∧ (∀ x, ‖σ (σ₁ x)‖ ≤ s x) ∧ (∀ x, s (D x) ≤ s x * B) ∧
      (∀ z, ev (σ t₀) (base z) = ρ (u z)) ∧
      (∀ i, ev (σ t₀) (coord i) = σ (γ (values y i))) ∧
      (∀ v, ev (σ t₀) (mark v) = ρ (Γ v)) ∧
      (∀ x, HasFPowerSeriesOnBall (fun z => ev z x)
        (FormalMultilinearSeries.ofScalars L (fun n : ℕ =>
          σ (σ₁ (D^[n] x)) * (n.factorial : L)⁻¹)) 0 (ENNReal.ofReal δ)) ∧
      a y j = threeGridTruncN6 σ₁ D f t₀ ⌈C * scale⌉₊) :
    let raw := productJet J (fun y j => MvPolynomial.map (eval₂Hom (algebraMap F K) (values y)) (P j))
    let sample := ((waveShear (productPerm d J π) raw).map (MvPolynomial.map σ)).map
      (eval (fun b => ρ (Γ b)))
    ∃ original : Matrix (JetIndex d J × G) (JetIndex d J × G) L,
      ((productJet J a).map σ - original).rank ≤ Fintype.card (JetIndex d J) * bad.card ∧
      ∀ i j, ‖(original - sample) i j‖ ≤ (2:ℝ)^(-40 * scale) := by

  apply threeGridPlaceGaussN6 J values P σ₀ U c read γ π hπ σ u ρ Γ compat a bad scale
    ultra (σ t₀) δ C r ht ratio hp hr budget (R := R) B hb hd
  intro y hy j hj
  obtain ⟨base,coord,mark,σ₁,D,s,ev,hs,hv,step,hb₀,hc,hm,flow,ha⟩ := flowData y hy j hj
  refine ⟨σ₁,D,eval₂Hom (eval₂Hom base coord) mark (P j),s,hs,hv,step,?_⟩
  rw [ha]
  exact threeGridPlaceSeriesN6 σ u ρ Γ (values y) γ (P j) base coord mark σ₁ D t₀
    ⌈C * scale⌉₊ δ ev ht hb₀ hc hm flow
#print axioms threeGridPlaceFlowGaussN6
end Q484.ChartPhysical
