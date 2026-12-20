import Q484.SignedFull.DirectFinalJetManySeries
import Q484.SignedFull.DirectFinalJetPost
open scoped NumberField
namespace Q484.CrystalFull
open MvPowerSeries Matrix Q484.Smooth Q484.Mixed Q484.Arch
variable {n : ℕ} {Y ι τ F K R : Type} [DecidableEq Y] [Nonempty Y] [Fintype Y] [CommRing R] [Field F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype ι] [Fintype τ] [Nonempty τ]
open Q484.Crystal Q484.JointCrystal Q484.Signed.Direct Q484.Criterion Q484.Tensor Q484.Readout
variable {I J₀ : Type} [Fintype I] [Fintype J₀] [Fintype (Col I J₀)] [DecidableEq (Col I J₀)] [DecidableEq τ]
def finalPostResult {V : Type} (φ : F →+* K) (x : V → K) (J : ℕ)
    (core : Matrix (JetIndex n J × Y) (JetIndex n J × Y) K)
    (pol : Matrix (JetIndex n J × Y) (JetIndex n J × Y) (MvPolynomial V F))
    (target : ℝ) : Prop :=
  ∀ (fixed : Y → MvPowerSeries (Fin n) F) (M₀ : ℝ), 0 ≤ M₀ →
      (∀ t (k : Fin n → ℕ), (∑ i, k i) < J →
        ‖φ (coeff (Finsupp.equivFunOnFinite.symm k) (fixed t))‖ ≤ M₀) →
    ∀ a b : JetIndex n J × Y,
    ‖(core * productJet J (fun t k => coeff (Finsupp.equivFunOnFinite.symm k)
      (MvPowerSeries.map φ (fixed t)))) a b -
      MvPolynomial.eval₂Hom φ x
        ((pol * (productJet J (fun t k => coeff (Finsupp.equivFunOnFinite.symm k)
          (fixed t))).map (MvPolynomial.C : F →+* MvPolynomial V F)) a b)‖ ≤ (2:ℝ)^(-40*target) * M₀
set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 750000 in
theorem jetManyFrames_post [NumberField F] (prime : ℕ) [Fact prime.Prime] [NormedAlgebra ℚ_[prime] K] (φ : F →+* K) (c : ι → τ) (A B : τ → Polynomial F)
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
    (hJ : 0 < J) (Ψ : MvPolynomial (MarkIndex I J₀ ⊕ (ι × Fin 3) ⊕ Unit ⊕ (J₀ × Bool)) F)
    (mark : ∀ t j, let z := jetLongNumerator (a₁ (c j)) (a₃ (c j)) (b₂ (c j)) (x t j) (y t j) (b t j); Nonempty (JetMarkedSection K (Ω j) (G j) (jetLongSeries i (z 0))
      (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) (r (c j)).c (r (c j)).B (r (c j)).α (r (c j)).β)),
    let ξ := fun j t => manyNodeMatrix K node (c j) *ᵥ finalSourceVector n₀ marks (label j) (re t)
    let S := fun t => jetPointFamily (jetManyLongAt c e a₁ a₃ b₂ (x t) (y t) (b t))
      (fun j => φ ((A (c j)).eval u)/2) ξ
    let s := Ψ.support
    let f := fun l => MvPolynomial.monomial (finalJetPsiEll l) (Ψ.coeff l)
    ∀ D b₀ : ℕ, Ψ.totalDegree ≤ D → 0 < b₀ →
    MvPolynomial.C (b₀ : F) * Ψ ∈ jetIntegral _ (integralClosure ℤ F).toSubring →
    ∀ (s₀ : I → F) (L target M : ℝ), 0 < L → ‖φ u‖ / ρ ≤ (2:ℝ)^(-L) →
    0 ≤ M → jetGaussNorm φ Ψ ≤ M →
    let W := max 0 (Real.logb 2 p)
    let W₁ := max bound ‖fun j => (φ (s₀ j))⁻¹‖
    let D₁ := bound
    let χ := finalJetMarkedChi (J:=J₀) (S:=τ) s₀
    let q₀ := finalJetMarkedQ (J:=J₀) (S:=τ) (I:=I) F
    let coeffBound := (max 1 bound)^D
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
    ∀ (row col : J₀ → I)
      (z₀ : Y → ι × Fin 3 → F)
      (_hz : ∀ t j, jetManyLongAt c (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ (x t) (y t) (b t) j = φ (z₀ t j))
      (shift : ℕ) (fp fa : K) 
      (x₀ : Y → F) (hx₀ : ∀ t, ‖φ (x₀ t)‖ ≤ 1) (tor : Y → J₀ → Fˣ)
      (ord : ℕ) (_ho : ord ≠ 0) (_ht : ∀ t j, (tor t j : F)^ord = 1),
    let scalar := fun t => (x₀ t : F)
    let power := @finalJetPsiScalar (MarkIndex I J₀) (ι × Fin 3) J₀
    let expo := @finalJetPsiWeight (MarkIndex I J₀) (ι × Fin 3) J₀
    let factor := fun l : (MarkIndex I J₀ ⊕ (ι × Fin 3) ⊕ Unit ⊕ (J₀ × Bool)) →₀ ℕ =>
      MvPolynomial.rename (Sum.inl : MarkIndex I J₀ → FinalParam I J₀ τ)
        (MvPolynomial.monomial (finalJetPsiMark l) (1:F))
    let ψ := MvPolynomial.eval₂Hom φ (manyEntries marks (fun s => (B₀ s)⁻¹ * manyNodeMatrix K node s))
    let extra := fun l t => finalJetExtra re (scalar t) (power l)
      (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ re (expo l) (tor t))
    let mat := fun s => (B₀ s)⁻¹ * manyNodeMatrix K node s
    let axis := fun j l => transportedJet mat curve n₀
      (fun t k => marks (.inl (t,k))) (fun t => marks (.inr t)) row col (ψ ∘ χ) (ψ ∘ q₀)
      (Pi.single (re l) 1) u₀ (.center j)
    let core := productJet J (fun t m => coeff (Finsupp.equivFunOnFinite.symm m)
      (finalJetPsiEval (MvPowerSeries.C.comp φ) (MvPowerSeries.C ∘ marks) (S t)
        (MvPowerSeries.C (φ (scalar t)) + MvPowerSeries.X (re.symm .scalar))
        (fun j => finalJetTorusSeries (Units.map φ.toMonoidHom (tor t j)) (axis j)) Ψ))
    let pol : Matrix (JetIndex n J × Y) (JetIndex n J × Y) (MvPolynomial (SignedSlot I J₀ τ) F) := Matrix.of fun a b =>
      (MvPolynomial.rename signedSlot (finalJetTranslate shift (∑ l ∈ s, factor l * productJet J (fun t =>
       Q484.Mixed.jetConvolution (fun m => finalJetPolynomial curve u₀ n₀ row col χ q₀ label re
        (fun j => (A (c j)).eval 0/2) (z₀ t) (Q l) m) (extra l t)) a b)))
    finalPostResult φ (finalJetSignedPoint shift marks B₀ node fp fa) J core pol target := by
  intro r
  obtain ⟨E,hE⟩ := jetManyFrames_series (Y:=Y) prime φ c A B h i hi hr hr' hp Δ c₄ hΔ he hc₄ curve u₀ label re hc bound hbound U frames
  refine ⟨E,fun u hu => ?_⟩
  obtain ⟨d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,hdet,est⟩ := hE u hu
  refine ⟨d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,hdet,?_⟩
  intro marks hmarks N node n₀ Ω G _ _ _ _ a₁ a₃ b₂ x y b J hJ Ψ mark ξ S s f D b₀ hf hb hint s₀ L target M hL hl' hM hm W W₁ D₁ χ q₀ coeffBound intermediate P H Q den cost
  have res := est marks hmarks N node n₀ Ω G a₁ a₃ b₂ x y b J hJ Ψ mark D b₀ hf hb hint
    s₀ L target M hL hl' hM hm
  refine ⟨res.1,?_⟩
  intro row col z₀ hz shift fp fa x₀ hx₀ tor ord ho ht scalar power expo factor ψ extra mat axis core pol fixed M₀ hM₀ hf₀
  exact finalJet_post (ε := (2:ℝ)^(-40*target)) φ (finalJetSignedPoint shift marks (fun s => (U s u e)⁻¹) node fp fa) J core pol fixed
    (Real.rpow_nonneg (by norm_num) _) hM₀
    (res.2 row col z₀ hz shift fp fa x₀ hx₀ tor ord ho ht) hf₀
#print axioms jetManyFrames_post
end Q484.CrystalFull

