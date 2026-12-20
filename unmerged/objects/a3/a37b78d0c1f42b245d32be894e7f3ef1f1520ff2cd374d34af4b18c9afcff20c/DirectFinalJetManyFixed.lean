import Q484.SignedFull.DirectFinalJetManyUniform
import Q484.SignedFull.DirectFinalJetManyBound
import Q484.SignedFull.DirectFinalJetManyDet
import Q484.SignedFull.DirectFinalJetManyRotated
namespace Q484.CrystalFull
open MvPowerSeries Matrix Q484.Smooth Q484.Mixed Q484.Arch
variable {n : ℕ} {Y ι τ F K R : Type} [DecidableEq Y] [Nonempty Y] [CommRing R] [Field F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype ι] [Fintype τ] [Nonempty τ]
open Q484.Crystal Q484.JointCrystal Q484.Signed.Direct Q484.Criterion Q484.Tensor Q484.Readout
variable {I J₀ : Type} [Fintype I] [Fintype J₀] [Fintype (Col I J₀)] [DecidableEq (Col I J₀)] [DecidableEq τ]
set_option maxHeartbeats 3500000 in
theorem jetManyFrames_fixed [NumberField F] (φ : F →+* K) (c : ι → τ) (A B : τ → Polynomial F)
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
    (hJ : 0 < J) (f : MvPolynomial (ι × Fin 3) F)
    (mark : ∀ t j, let z := jetLongNumerator (a₁ (c j)) (a₃ (c j)) (b₂ (c j)) (x t j) (y t j) (b t j); Nonempty (JetMarkedSection K (Ω j) (G j) (jetLongSeries i (z 0))
      (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) (r (c j)).c (r (c j)).B (r (c j)).α (r (c j)).β)),
    let ξ := fun j t => manyNodeMatrix K node (c j) *ᵥ finalSourceVector n₀ marks (label j) (re t)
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
    ∀ (row col : J₀ → I) (χ q₀ : I → MvPolynomial (FinalParam I J₀ τ) F)
      (z₀ : Y → ι × Fin 3 → F)
      (_hz : ∀ t j, jetManyLongAt c (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ (x t) (y t) (b t) j = φ (z₀ t j))
      (shift : ℕ) (fp fa : K) (a b : JetIndex n J × Y),
    ‖productJet J (fun t m => coeff (Finsupp.equivFunOnFinite.symm m)
      (MvPolynomial.aeval (S t) (MvPolynomial.map φ f))) a b -
     MvPolynomial.eval₂Hom φ (finalJetSignedPoint shift marks B₀ node fp fa)
      (MvPolynomial.rename signedSlot (finalJetTranslate shift (productJet J (fun t m =>
       finalJetPolynomial curve u₀ n₀ row col χ q₀ label re
        (fun j => (A (c j)).eval 0/2) (z₀ t) Q m) a b)))‖ ≤ (2:ℝ)^(-40*P) := by
  intro r
  obtain ⟨E,hE⟩ := jetManyFrames_uniform (Y:=Y) φ c A B h i hi hr hr' hp Δ c₄ hΔ he hc₄ bound U frames
  refine ⟨E,fun u hu => ?_⟩
  obtain ⟨d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,est⟩ := hE u hu
  refine ⟨d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,?_⟩
  intro B₀
  have hdet (s) : (U s u e).det = 1 := (frames s).det (zero_le_one.trans hbound) hu es
  refine ⟨fun s => by simp [B₀,det_nonsing_inv,hdet],?_⟩
  intro marks hmarks N node n₀ Ω G _ _ _ _ a₁ a₃ b₂ x y b J hJ f mark ξ S D b₀ hf hb hint W L P M hW hw hL hl hM hm H Q den cost
  have hξ (j t a) : ‖ξ j t a‖ ≤ bound :=
    (finalJetManyBound_entry node (c j) n₀ marks (label j) (re t) a).trans (max_le hbound hmarks)
  have res := est ξ hξ Ω G a₁ a₃ b₂ x y b J hJ f mark D b₀ hf hb hint W L P M hW hw hL hl hM hm
  refine ⟨res.1,res.2.1,res.2.2.1,res.2.2.2.1,res.2.2.2.2.1,?_⟩
  intro row col χ q₀ z₀ hz shift fp fa a' b'
  exact finalJetMany_rotated φ J curve u₀ n₀ row col χ q₀ label re marks (fun s => U s u e)
    node fp fa hdet shift c hc A z₀
    (fun t => jetManyLongAt c (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ (x t) (y t) (b t))
    hz (fun j t => finalSourceVector n₀ marks (label j) (re t)) (fun _ _ => rfl) Q S f P a' b'
    (res.2.2.2.2.2 a' b')

#print axioms jetManyFrames_fixed
end Q484.CrystalFull
