import Q484.JointCrystal.ManyPairSampling
import Q484.JointCrystal.ManyPairConjugateData
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General
open Q484.Main Q484.Scales Q484.Stopping Q484.Upper Filter
open Q484.Division Q484.Readout Q484.MovingCompare
attribute [local instance] primeFact weierstrassAction
open Q484.Smooth Q484.Tensor
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

theorem ManyStreamModels.of_pair_conjugate {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {K : Type} [Field K] [NumberField K]
    {Ω : Type} [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ] [IsGalois K Ω]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    {d : ℕ} (h₀ : Fin d ≃ Q484.CrystalFull.Letter ι)
    (A : Frame ℂ) (U : ι → Frame ℂ) (hA : A.det ≠ 0) (hU : ∀ i, (U i).det ≠ 0)
    {e : Words ι m} {initial : Set (Words ι m → ℤ)}
    {p b : ℕ} {j q : ℕ → ℕ} {P : ℕ → Finset ℕ} [∀ r, ∀ l : ↥(P r), Fact l.val.Prime]
    (hb : 0 < b)
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e (pairColumn m A U) initial (2*m) p b (d^(2*m)) r (j r) (q r) (P r))
    (primes : ∀ᶠ r in atTop, P r = primeWindowSet (window b r (j r)))
    (hk : 2 ≤ (2*m)) {a : ℝ} (ha : 0 < a) (hchoose : b = 100*(d^(2*m))*(2*m))
    (ha' : a = 1/(b:ℝ)) (C z₀ : ℝ) (d₀ exponent cc : ℕ)
    (hd₀ : 2 ≤ d₀) (hde : d₀ ≤ exponent+135) (he : 3*(10*z₀)+4 ≤ ((exponent+135:ℕ):ℝ))
    (hz : 2*(((2*m:ℕ):ℝ)+65) ≤ z₀) (hz' : ((d₀+10:ℕ):ℝ) ≤ 10*z₀)
    (hd : 0 < d) (hdphys : 2*m+75 ≤ windowPhysicalDegree d₀) (he' : 29 ≤ exponent)
    (B₀ : ℝ) (hB₀ : 1 ≤ B₀) (hdBox : 2*m+75 ≤ d₀)
    {T₀ : ℝ} (hT : 0 ≤ T₀) (b₀ : ℕ)
    (hC : ((d₀+6:ℕ):ℝ)+1+T₀+((2*m:ℕ):ℝ)+70+((b₀:ℝ)+1)+1+20 ≤ C)
    (n₀ D₀ d₁ : ℕ) (Q₀ F₀ : ℝ) (ξ : Type) [Fintype ξ]
    (inv : Fin (2*m) → Matrix (Fin d) (Fin d) ℂ) (hAM : ∀ i, inv i * manyBoxBasis h₀ A U = 1)
    (hM : ∀ i j, ‖manyBoxBasis h₀ A U i j‖ ≤ B₀) (hInv : ∀ t i j, ‖inv t i j‖ ≤ B₀)
    (ell : ∀ i, (E i).IsElliptic)
    (S₀ : Finset ℕ) (hs₀ : ∀ p ∈ S₀, Nat.Prime p)
    (D : ℕ → IntermediateField K Ω) [∀ r, FiniteDimensional K (D r)]
    [∀ r, NumberField (D r)] [∀ r, IsGalois K (D r)] (u : ℕ) :
    let F := fun r => stageSystem (pairColumn m A U) initial (d^(2*m)) (level b (d^(2*m))) (cutoff b) r (j r)
    let N := fun r => (Q484.Main.sampledIndex (F r) (P r) (q r))^(2*m)
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    (∀ᶠ r in atTop, Module.finrank K (D r) ≤ N r ^ u ∧
      unramifiedOutside K (D r) (S₀ ∪ (N r).primeFactors)) →
    (∀ S : Finset ℕ, S₀ ⊆ S → (∀ p ∈ S, Nat.Prime p) →
    ∀ (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (Words ι m → ZMod l.val))
      (h : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l)), ∀ᶠ r in atTop,
      ∀ [NeZero (N r)] (hq : q r ∣ N r) (hd : ∀ l : ↥(P r), l.val ∣ N r)
        (M : IntermediateField K Ω) [FiniteDimensional K M] [IsGalois K M]
        [NumberField M] [IsScalarTower ℚ K M] [Fintype (M ≃ₐ[K] M)],
        D r ≤ M → Module.finrank K M ≤ N r ^ (u + 4 * (Fintype.card ι + 1)) →
        unramifiedOutside K M (S ∪ (N r).primeFactors) →
        (Module.finrank ℚ M : ℝ) + rootDiscr M ≤
          divisionBoundConstant K S * (N r : ℝ) ^ (u + 4 * (Fintype.card ι + 1) + 1) →
        ∀ ρ : (M ≃ₐ[K] M) →* CoordinateAut (Q484.CrystalFull.Letter ι) (N r),
        (∀ g : Ω ≃ₐ[K] Ω, ρ (g.restrictNormal M) = manyNodeLetterAct betti (N r) (NeZero.ne _) g) →
        (∀ (g : Ω ≃ₐ[K] Ω) x i t, manyNodeDecode betti (N r) (ρ (g.restrictNormal M) x) i t =
          torsionTranslate (N r) g (manyNodeDecode betti (N r) x i t)) →
        let act := (orderedTensor (ZMod (N r)) (Q484.CrystalFull.Letter ι) (2*m)).comp ρ
        Q484.Local.complexBallApproximation M ∧
        ∀ [Nonempty (Fin ⌈X (sampledIndex (F r) (P r) (q r))^3⌉₊)] (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        let H := samplingSubgroup e (P r) hq hd (fun l => pulledGraph (h r l) (z l))
        (Finset.univ.image (fun g : M ≃ₐ[K] M =>
          H.map (act g).toAddEquiv.toAddMonoidHom)).card ≤ N r ^ (4 * (Fintype.card ι + 1)) →
        let s := sampledIndex (F r) (P r) (q r)
        let event := fun g : M ≃ₐ[K] M => complementEvent (W r) (B r) (h r)
          (fun l => reduceRepresentation (hd l) act) (Q484.Scales.count b r (j r)) g z
        (badSet event).Nonempty → H.index = s → ¬ p ∣ s →
          (∀ [Fintype H], sampledBounds (pairColumn m A U) s (2*m) (N r) H) →
          ManyPairConjugateData (n:=m) h₀ A U d₀ exponent cc b₀ n₀ D₀ d₁ Q₀ F₀ ξ s
          (degree b r (j r)) H ρ event) →
    ManyStreamModels betti e (pairColumn m A U) initial (2*m) b (d^(2*m)) j q P := by
  intro F N W base build
  refine ManyStreamModels.of_pair_sampling betti h₀ A U hA hU hb sel primes hk ha hchoose ha' C z₀
    d₀ exponent cc hd₀ hde he hz hz' ell S₀ hs₀ D u base ?_
  intro S sub pr B h
  have ready := manyPairChainConjugate h₀ A U (curveBoxScales hb sel) a C d₀ exponent cc
    hk hd hdphys he' B₀ hB₀ ha hdBox hT b₀ hC n₀ D₀ d₁ Q₀ F₀ ξ inv hAM hM hInv
  filter_upwards [build S sub pr B h,ready] with r data install
  intro nz hq hd M fd gal nf tower fin le rank unram price ρ hρ decode act
  obtain ⟨fw,letters⟩ := data hq hd M le rank unram price ρ hρ decode
  refine ⟨fw,?_⟩
  intro ne z H bound s event bad hi hp sampled
  exact install (K:=↥M) (K₀:=K) H ρ event hi (letters z bound bad hi hp sampled)

#print axioms ManyStreamModels.of_pair_conjugate
end Q484.JointCrystal
