import Q484.CrystalFull.JetManyFramesForty
import Q484.SignedFull.JetTransportProductCoeff
namespace Q484.CrystalFull
open MvPowerSeries Matrix Q484.Smooth Q484.Mixed Q484.Arch
variable {n : ℕ} {Y ι τ F K R : Type} [DecidableEq Y] [Nonempty Y] [CommRing R] [Field F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype ι] [Fintype τ] [Nonempty τ]
set_option maxHeartbeats 2600000 in
theorem jetManyFrames_uniform [NumberField F] (φ : F →+* K) (c : ι → τ) (A B : τ → Polynomial F)
    (h : ∀ s, (A s^3-27*B s^2).eval 0 ≠ 0)
    (i : R →+* K) (hi : ∀ a, ‖i a‖ ≤ 1)
    {ρ p : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) (hp : 1 < p)
    (Δ c₄ : τ → Polynomial R) (hΔ : ∀ s, IsUnit ((Δ s).eval 0)) (he : ∀ s, (A s^3-27*B s^2).map φ = (Δ s).map i)
    (hc₄ : ∀ s, Polynomial.C (12:K) * (A s).map φ = (c₄ s).map i) 
    (N : ℝ)
    (U : τ → F → (PowerSeries R →+* K) → Matrix (Fin 2) (Fin 2) K)
    (frames : ∀ s, JetManyFrames (σ:=Fin n) φ (A s) (B s) (h s) i ρ N (U s)) :
    let r := fun s => jetStandardBase (σ := Fin n) φ (A s) (B s) (h s)
    ∃ E : ℕ, ∀ (u : F), ‖φ u‖ < ρ →
    ∃ d₀ r₀ k : ℕ, ∃ C₀ : ℝ, 0 < d₀ ∧ 0 < r₀ ∧ 0 ≤ C₀ ∧ ∃ e : PowerSeries R →+* K, e PowerSeries.X = φ u ∧
    (∀ s : PowerSeries R, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) ∧
    ∀ (ξ : ι → Fin n → Fin 2 → K) (hξ : ∀ j t b, ‖ξ j t b‖ ≤ N) (Ω G : ι → Type*) [∀ j, Field (Ω j)] [∀ j, CharZero (Ω j)] [∀ j, Algebra K (Ω j)] [∀ j, AddCommGroup (G j)]
    (a₁ a₃ b₂ : τ → PowerSeries R) (x y b : Y → ι → PowerSeries R) (J : ℕ)
    (hJ : 0 < J) (f : MvPolynomial (ι × Fin 3) F)
    (mark : ∀ t j, let z := jetLongNumerator (a₁ (c j)) (a₃ (c j)) (b₂ (c j)) (x t j) (y t j) (b t j); Nonempty (JetMarkedSection K (Ω j) (G j) (jetLongSeries i (z 0))
      (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) (r (c j)).c (r (c j)).B (r (c j)).α (r (c j)).β)),
    let T := fun t => jetPointFamily (jetManyLongAt c (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ (x t) (y t) (b t))
      (fun j => φ ((A (c j)).eval 0)/2) (fun j k => U (c j) u e *ᵥ ξ j k)
    let S := fun t => jetPointFamily (jetManyLongAt c e a₁ a₃ b₂ (x t) (y t) (b t))
      (fun j => φ ((A (c j)).eval u)/2) ξ
    ∀ D b₀ : ℕ, f.totalDegree ≤ D → 0 < b₀ →
    MvPolynomial.C (b₀ : F) * f ∈ jetIntegral _ (integralClosure ℤ F).toSubring →
    ∀ W L P M : ℝ, 0 ≤ W → p ≤ (2:ℝ)^W → 0 < L → ‖φ u‖ / ρ ≤ (2:ℝ)^(-L) →
    0 ≤ M → jetGaussNorm φ f ≤ M →
    let H := ⌈(W*(E*(D+J+1) : ℕ) + (40*P + Real.logb 2 (max 1 M)))/L⌉₊
    let Q := jetManyTransport c A B f u H
    let den := r₀^(D+H*k)*(H.factorial*d₀^H*b₀)
    let cost := (H:ℝ)*Real.log ((H:ℝ)+2)+C₀*((D:ℝ)+H)
    0 < den ∧ Real.log den ≤ Real.log b₀ + cost ∧
    Q.totalDegree ≤ D+H*k ∧
    MvPolynomial.C (den : F) * Q ∈ jetIntegral _ (integralClosure ℤ F).toSubring ∧
    (∀ ψ : F →+* ℂ, Real.log (max 1 (simplexMass (MvPolynomial.map ψ (MvPolynomial.C (den : F) * Q)))) ≤
      Real.log b₀ + Real.log (max 1 (simplexMass (MvPolynomial.map ψ f))) + 2*cost) ∧
    ∀ a b : JetIndex n J × Y,
    ‖productJet J (fun t m => coeff (Finsupp.equivFunOnFinite.symm m)
      (MvPolynomial.aeval (S t) (MvPolynomial.map φ f))) a b -
     productJet J (fun t m => coeff (Finsupp.equivFunOnFinite.symm m)
      (MvPolynomial.aeval (T t) (MvPolynomial.map φ Q))) a b‖ ≤ (2:ℝ)^(-40*P) := by
  intro r
  unfold JetManyFrames at frames
  dsimp only at frames
  choose Q D frame using frames
  obtain ⟨q,hq⟩ := (Set.finite_range Q).bddAbove
  obtain ⟨dn,hn⟩ := (Set.finite_range D).bddAbove
  obtain ⟨E,hE⟩ := jetManyReceive (σ:=Fin n) (q:=q) (N:=dn) φ c A B h i hi hr hr' hp Δ c₄ hΔ he hc₄
  refine ⟨E,fun u hu => ?_⟩
  obtain ⟨d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,bound⟩ := hE u hu
  refine ⟨d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,?_⟩
  intro ξ hξ Ω G _ _ _ _ a₁ a₃ b₂ x y b J hJ f mark T S D b₀ hf hb hint W L P M hW hw hL' hl hM hm H Q den cost
  choose a h₁ h₂ h₃ hder hL hv using fun j => frame (c j) u hu e es (ξ j) (hξ j)
  have est := fun (t : Y) (d : Fin n →₀ ℕ) (hj : d.degree < J) =>
    let v := bound Ω G a₁ a₃ b₂ (x t) (y t) (b t) J d hj f a (mark t) h₃ hder
      (fun j k l m hm => (hL j k l m hm).trans
        (mul_le_mul_of_nonneg_right (hq (Set.mem_range_self (c j))) (Nat.cast_nonneg m)))
      (fun j t k => (hv j t k).trans (hn (Set.mem_range_self (c j))))
      D b₀ hf hb hint W L ((40*P + Real.logb 2 (max 1 M))/30) M hW hw hL' hl hM hm
    show _ from v
  dsimp only at est
  rw [show (30:ℝ)*((40*P + Real.logb 2 (max 1 M))/30) = 40*P + Real.logb 2 (max 1 M) by ring] at est
  simp only [h₁,h₂] at est
  have az := est (Classical.arbitrary Y) 0 (by simpa using hJ)
  refine ⟨az.1,az.2.1,az.2.2.1,az.2.2.2.1,az.2.2.2.2.1,?_⟩
  exact productJet_transport_coeff (J := J)
    (fun t => MvPolynomial.aeval (S t) (MvPolynomial.map φ f))
    (fun t => MvPolynomial.aeval (T t) (MvPolynomial.map φ Q))
    (by positivity) (fun t d hj => (est t d hj).2.2.2.2.2.trans (jetManyFrames_absorb P M))

#print axioms jetManyFrames_uniform
end Q484.CrystalFull
