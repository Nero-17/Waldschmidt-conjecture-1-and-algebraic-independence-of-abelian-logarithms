import Q484.SignedFull.DirectFinalJetManyPrecise
namespace Q484.CrystalFull
open MvPowerSeries Matrix Q484.Smooth Q484.Mixed Q484.Arch
variable {n : ℕ} {Y ι τ F K R : Type} [DecidableEq Y] [Nonempty Y] [CommRing R] [Field F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype ι] [Fintype τ] [Nonempty τ]
open Q484.Crystal Q484.JointCrystal Q484.Signed.Direct Q484.Criterion Q484.Tensor Q484.Readout
variable {I J₀ : Type} [Fintype I] [Fintype J₀] [Fintype (Col I J₀)] [DecidableEq (Col I J₀)] [DecidableEq τ]
set_option maxHeartbeats 3500000 in
theorem jetManyFrames_weighted [NumberField F] (prime : ℕ) [Fact prime.Prime] [NormedAlgebra ℚ_[prime] K] (φ : F →+* K) (c : ι → τ) (A B : τ → Polynomial F)
    (h : ∀ s, (A s^3-27*B s^2).eval 0 ≠ 0)
    (i : R →+* K) (hi : ∀ a, ‖i a‖ ≤ 1)
    {ρ p : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) (hp : 1 < p)
    (Δ c₄ : τ → Polynomial R) (hΔ : ∀ s, IsUnit ((Δ s).eval 0)) (he : ∀ s, (A s^3-27*B s^2).map φ = (Δ s).map i)
    (hc₄ : ∀ s, Polynomial.C (12:K) * (A s).map φ = (c₄ s).map i) 
    (curve : I → τ) (u₀ : τ) (label : ι → I ⊕ Fin 2) (re : Fin n ≃ Col I J₀)
    (hc : ∀ j, c j = (label j).elim curve (fun _ => u₀))
    (bound : ℝ) (hbound : 1 ≤ bound)
    (U : τ → F → (PowerSeries R →+* K) → Matrix (Fin 2) (Fin 2) K)
    (frames : ∀ s, JetManyFrames (σ:=Fin n) φ (A s) (B s) (h s) i ρ bound (U s)) :
    let r := fun s => jetStandardBase (σ := Fin n) φ (A s) (B s) (h s)
    ∃ E : ℕ, ∀ (u : F), ‖φ u‖ < ρ →
    ∃ d₀ r₀ k : ℕ, ∃ C₀ : ℝ, 0 < d₀ ∧ 0 < r₀ ∧ 0 ≤ C₀ ∧ ∃ e : PowerSeries R →+* K, e PowerSeries.X = φ u ∧
    (∀ s : PowerSeries R, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) ∧
    let B₀ := fun s => (U s u e)⁻¹
    (∀ s, (B₀ s).det = 1) ∧
    ∀ (marks : MarkIndex I J₀ → K) (_hm : ‖marks‖ ≤ bound)
    (N : ℕ) (node : ManyNode τ N) (n₀ : ℕ) (Ω G : ι → Type*) [∀ j, Field (Ω j)] [∀ j, CharZero (Ω j)] [∀ j, Algebra K (Ω j)] [∀ j, AddCommGroup (G j)]
    (a₁ a₃ b₂ : τ → PowerSeries R) (x y b : Y → ι → PowerSeries R) (J : ℕ)
    (hJ : 0 < J) (Λ : Type) (s : Finset Λ) (f : Λ → MvPolynomial (ι × Fin 3) F)
    (mark : ∀ t j, let z := jetLongNumerator (a₁ (c j)) (a₃ (c j)) (b₂ (c j)) (x t j) (y t j) (b t j); Nonempty (JetMarkedSection K (Ω j) (G j) (jetLongSeries i (z 0))
      (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) (r (c j)).c (r (c j)).B (r (c j)).α (r (c j)).β)),
    let ξ := fun j t => manyNodeMatrix K node (c j) *ᵥ finalSourceVector n₀ marks (label j) (re t)
    let S := fun t => jetPointFamily (jetManyLongAt c e a₁ a₃ b₂ (x t) (y t) (b t))
      (fun j => φ ((A (c j)).eval u)/2) ξ
    ∀ D b₀ : ℕ, (∀ l ∈ s, (f l).totalDegree ≤ D) → 0 < b₀ →
    (∀ l ∈ s, MvPolynomial.C (b₀ : F) * f l ∈ jetIntegral _ (integralClosure ℤ F).toSubring) →
    ∀ W L target M W₁ D₁ coeffBound : ℝ, 0 ≤ W → p ≤ (2:ℝ)^W → 0 < L → ‖φ u‖ / ρ ≤ (2:ℝ)^(-L) →
    0 ≤ M → (∀ l ∈ s, jetGaussNorm φ (f l) ≤ M) →
    let intermediate := target + Real.logb 2 (max 1 coeffBound)/40
    let P := intermediate + Real.logb 2 (max 1 ((max 1 (max W₁ (max D₁ bound))*2)^J))/40
    let H := ⌈(W*(E*(D+J+1) : ℕ) + (40*P + Real.logb 2 (max 1 M)))/L⌉₊
    let Q := fun l => jetManyTransport c A B (f l) u H
    let den := r₀^(D+H*k)*(H.factorial*d₀^H*b₀)
    let cost := (H:ℝ)*Real.log ((H:ℝ)+2)+C₀*((D:ℝ)+H)
    (∀ l ∈ s, 0 < den ∧ Real.log den ≤ Real.log b₀ + cost ∧
    (Q l).totalDegree ≤ D+H*k ∧
    MvPolynomial.C (den : F) * Q l ∈ jetIntegral _ (integralClosure ℤ F).toSubring ∧
    (∀ ψ : F →+* ℂ, Real.log (max 1 (simplexMass (MvPolynomial.map ψ (MvPolynomial.C (den : F) * Q l)))) ≤
      Real.log b₀ + Real.log (max 1 (simplexMass (MvPolynomial.map ψ (f l)))) + 2*cost)) ∧
    ∀ (row col : J₀ → I) (χ q₀ : I → MvPolynomial (FinalParam I J₀ τ) F)
      (z₀ : Y → ι × Fin 3 → F)
      (_hz : ∀ t j, jetManyLongAt c (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ (x t) (y t) (b t) j = φ (z₀ t j))
      (shift : ℕ) (fp fa : K) 
      (scalar : Y → F) (power : Λ → ℕ) (expo : Λ → J₀ → ℤ) (tor : Y → J₀ → Fˣ)
      (scalarInt : ∀ t, ‖φ (scalar t)‖ ≤ 1) (unit : ∀ t j, ‖φ (tor t j : F)‖ = 1)
      (factor : Λ → MvPolynomial (FinalParam I J₀ τ) F),
    let ψ := MvPolynomial.eval₂Hom φ (manyEntries marks (fun s => (B₀ s)⁻¹ * manyNodeMatrix K node s))
    let extra := fun l t => finalJetExtra re (scalar t) (power l)
      (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ re (expo l) (tor t))
    let mat := fun s => (B₀ s)⁻¹ * manyNodeMatrix K node s
    let weights := fun a l => ∑ j, (expo a j : K) * transportedJet mat curve n₀
      (fun t k => marks (.inl (t,k))) (fun t => marks (.inr t)) row col (ψ ∘ χ) (ψ ∘ q₀)
      (Pi.single (re l) 1) u₀ (.center j)
    (∀ i, ‖ψ (χ i)‖ ≤ W₁) → (∀ i, ‖ψ (q₀ i)‖ ≤ D₁) →
    (∀ l ∈ s, ‖ψ (factor l)‖ ≤ coeffBound) →
    ∀ a b : JetIndex n J × Y,
    ‖(∑ l ∈ s, ψ (factor l) * productJet J (fun t => Q484.Mixed.jetConvolution (fun m => coeff (Finsupp.equivFunOnFinite.symm m)
      (MvPolynomial.aeval (S t) (MvPolynomial.map φ (f l)))) (finalJetExtraValue re (φ (scalar t)) (power l)
        (torusJet (fun j => Units.map φ.toMonoidHom (tor t j)) (expo l) (weights l)))) a b) -
     MvPolynomial.eval₂Hom φ (finalJetSignedPoint shift marks B₀ node fp fa)
      (MvPolynomial.rename signedSlot (finalJetTranslate shift (∑ l ∈ s, factor l * productJet J (fun t =>
       Q484.Mixed.jetConvolution (fun m => finalJetPolynomial curve u₀ n₀ row col χ q₀ label re
        (fun j => (A (c j)).eval 0/2) (z₀ t) (Q l) m) (extra l t)) a b)))‖ ≤ (2:ℝ)^(-40*target) := by
  intro r
  obtain ⟨E,hE⟩ := jetManyFrames_precise (Y:=Y) prime φ c A B h i hi hr hr' hp Δ c₄ hΔ he hc₄ curve u₀ label re hc bound hbound U frames
  refine ⟨E,fun u hu => ?_⟩
  obtain ⟨d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,hdet,est⟩ := hE u hu
  refine ⟨d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,hdet,?_⟩
  intro marks hmarks N node n₀ Ω G _ _ _ _ a₁ a₃ b₂ x y b J hJ Λ s f mark ξ S D b₀ hf hb hint W L target M W₁ D₁ coeffBound hW hw hL hl' hM hm intermediate P H Q den cost
  have res (l) (hl : l ∈ s) := est marks hmarks N node n₀ Ω G a₁ a₃ b₂ x y b J hJ (f l) mark D b₀ (hf l hl) hb (hint l hl) W L intermediate M W₁ D₁ hW hw hL hl' hM (hm l hl)
  constructor
  · intro l hl
    have v := res l hl
    exact ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1⟩
  intro row col χ q₀ z₀ hz shift fp fa scalar power expo tor hs ht factor ψ extra mat weights hχ hq hfac a' b'
  rw [map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro l hl
  rw [map_mul, map_mul, map_mul, finalJetSigned_point_eval φ marks _ node fp fa hdet (factor l)]
  have he := (res l hl).2.2.2.2.2 row col χ q₀ z₀ hz shift fp fa scalar (power l) (expo l) tor hs ht hχ hq a' b'
  change ‖ψ (factor l) * _ - ψ (factor l) * _‖ ≤ _
  rw [← mul_sub, norm_mul, mul_comm]
  exact (mul_le_mul he (hfac l hl) (norm_nonneg _) (by positivity)).trans (jetConvBudget_log le_rfl)
#print axioms jetManyFrames_weighted
end Q484.CrystalFull
