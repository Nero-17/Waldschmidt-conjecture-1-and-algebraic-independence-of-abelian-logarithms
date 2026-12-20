import Q484.CrystalFull.JetManyReceive
import Q484.JointCrystal.ManyArithmeticEntry
open scoped Classical
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Crystal Q484.Readout
open MvPowerSeries Matrix Q484.Smooth
variable {Z ι τ F K R : Type} [CommRing R] [Field F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype Z] [DecidableEq Z] [Fintype ι] [Fintype τ] [Nonempty τ]
set_option maxHeartbeats 2600000 in
theorem manyActualEntry [NumberField F] (φ : F →+* K) (c : ι → τ) (A B : τ → Polynomial F)
    (h : ∀ s, (A s^3-27*B s^2).eval 0 ≠ 0)
    (i : R →+* K) (hi : ∀ a, ‖i a‖ ≤ 1)
    {ρ p q N : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) (hp : 1 < p)
    (Δ c₄ : τ → Polynomial R) (hΔ : ∀ s, IsUnit ((Δ s).eval 0)) (he : ∀ s, (A s^3-27*B s^2).map φ = (Δ s).map i)
    (hc₄ : ∀ s, Polynomial.C (12:K) * (A s).map φ = (c₄ s).map i) :
    let r := fun s => jetStandardBase (σ := Letter Z) φ (A s) (B s) (h s)
    ∃ E : ℕ, ∀ (u : F), ‖φ u‖ < ρ →
    ∃ d₀ r₀ k : ℕ, ∃ C₀ : ℝ, 0 < d₀ ∧ 0 < r₀ ∧ 0 ≤ C₀ ∧ ∃ e : PowerSeries R →+* K, e PowerSeries.X = φ u ∧
    (∀ s : PowerSeries R, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) ∧
    ∀ (Ω G : ι → Type*) [∀ j, Field (Ω j)] [∀ j, CharZero (Ω j)] [∀ j, Algebra K (Ω j)] [∀ j, AddCommGroup (G j)]
    (a₁ a₃ b₂ : τ → PowerSeries R) (x y b : ι → PowerSeries R) (J : ℕ)
    (l : ℕ) (hj : 2*l < J) (f : MvPolynomial (ι × Fin 3) F)
    (a : ι → JetFrameData (Letter Z) K (φ u))
    (mark : ∀ j, let z := jetLongNumerator (a₁ (c j)) (a₃ (c j)) (b₂ (c j)) (x j) (y j) (b j); Nonempty (JetMarkedSection K (Ω j) (G j) (jetLongSeries i (z 0))
      (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) (r (c j)).c (r (c j)).B (r (c j)).α (r (c j)).β))
    (hc : ∀ j, (a j).c.val = (r (c j)).c)
    (hl : ∀ j, (a j).L.map PowerSeries.derivative = !![(r (c j)).α,(r (c j)).β;-(r (c j)).k,-(r (c j)).α] * (a j).L)
    (hL : ∀ j b k (n : ℕ), 0 < n → ‖PowerSeries.coeff n ((a j).L b k)‖ ≤ q*n)
    (hv : ∀ j t b, ‖((a j).B *ᵥ (a j).ξ t) b‖ ≤ N),
    let T := jetPointFamily (jetManyLongAt c (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ x y b)
      (fun j => φ ((A (c j)).eval 0)/2) (fun j k => (a j).B *ᵥ (a j).ξ k)
    let S := jetPointFamily (jetManyLongAt c e a₁ a₃ b₂ x y b)
      (fun j => φ ((A (c j)).eval u)/2) (fun j => (a j).ξ)
    ∀ D b₀ : ℕ, f.totalDegree ≤ D → 0 < b₀ →
    MvPolynomial.C (b₀ : F) * f ∈ jetIntegral _ (integralClosure ℤ F).toSubring →
    ∀ W L P M : ℝ, 0 ≤ W → p ≤ (2:ℝ)^W → 0 < L → ‖φ u‖ / ρ ≤ (2:ℝ)^(-L) →
    0 ≤ M → jetGaussNorm φ f ≤ M →
    let H := ⌈(W*(E*(D+J+1) : ℕ) + 30*P)/L⌉₊
    let Q := jetManyTransport c A B f u H
    let den := r₀^(D+H*k)*(H.factorial*d₀^H*b₀)
    let cost := (H:ℝ)*Real.log ((H:ℝ)+2)+C₀*((D:ℝ)+H)
    0 < den ∧ Real.log den ≤ Real.log b₀ + cost ∧
    Q.totalDegree ≤ D+H*k ∧
    MvPolynomial.C (den : F) * Q ∈ jetIntegral _ (integralClosure ℤ F).toSubring ∧
    (∀ ψ : F →+* ℂ, Real.log (max 1 (simplexMass (MvPolynomial.map ψ (MvPolynomial.C (den : F) * Q)))) ≤
      Real.log b₀ + Real.log (max 1 (simplexMass (MvPolynomial.map ψ f))) + 2*cost) ∧
    ∀ w : Fin (2*l) → Letter Z,
    let d : Letter Z →₀ ℕ := ∑ t, Finsupp.single (w t) 1
    ‖MvPowerSeries.coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      MvPowerSeries.coeff d (MvPolynomial.aeval T (MvPolynomial.map φ Q))‖ ≤ (2:ℝ)^(-30*P)*M := by
  intro r
  obtain ⟨E,hE⟩ := jetManyReceive (σ:=Letter Z) (q:=q) (N:=N) φ c A B h i hi hr hr' hp Δ c₄ hΔ he hc₄
  refine ⟨E,fun u hu => ?_⟩
  obtain ⟨d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,bound⟩ := hE u hu
  refine ⟨d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,?_⟩
  intro Ω G _ _ _ _ a₁ a₃ b₂ x y b J l hj f a mark hc hl hL hv T S D b₀ hf hb hi' W L P M hW hw hL' hl' hM hm H
  have aux := fun d hdeg => bound Ω G a₁ a₃ b₂ x y b J d hdeg f a mark hc hl hL hv D b₀ hf hb hi' W L P M hW hw hL' hl' hM hm
  obtain ⟨hpos,hlog,hdeg,hint,harch,_⟩ := aux 0 (by simp; omega)
  refine ⟨hpos,hlog,hdeg,hint,harch,?_⟩
  intro w d
  exact (aux d (by simpa [d,map_sum] using hj)).2.2.2.2.2

#print axioms manyActualEntry
theorem manyActualEntry_contract {Z K : Type} [Fintype Z] [DecidableEq Z]
    [NormedField K] [CharZero K] [IsUltrametricDist K]
    {N : ℕ} (l : ℕ) (B : Z → Frame K) (a : ManyNode Z N) (fp fa : K)
    (h : manyReceivingJet l B a fp fa = pureCoordinates (2*l) (manyDirection Z K))
    (S T : MvPowerSeries (Letter Z) K) (weight : (Fin (2*l) → Letter Z) → ℕ)
    (δ : ℝ) (hd : 0 ≤ δ)
    (he : ∀ w : Fin (2*l) → Letter Z, let d : Letter Z →₀ ℕ := ∑ t, Finsupp.single (w t) 1
      ‖MvPowerSeries.coeff d S - MvPowerSeries.coeff d T‖ ≤ δ) :
    let entry := fun (U : MvPowerSeries (Letter Z) K) (w : Fin (2*l) → Letter Z) =>
      (weight w : K) * MvPowerSeries.coeff (∑ t, Finsupp.single (w t) 1) U
    ‖(∑ w, entry S w * pureCoordinates (2*l) (manyDirection Z K) w) -
      (∑ w, entry T w * manyReceivingJet l B a fp fa w)‖ ≤ δ := by
  intro entry
  refine many_receiving_entry l B a fp fa h (RingHom.id K) (fun _ => rfl)
    IsUltrametricDist.norm_add_le_max _ _ (entry S) (entry T) rfl rfl δ hd ?_
  intro w
  unfold entry
  rw [← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans (he w)

#print axioms manyActualEntry_contract
end Q484.JointCrystal


