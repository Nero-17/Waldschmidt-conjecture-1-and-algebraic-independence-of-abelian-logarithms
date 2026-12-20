import Q484.JointCrystal.ManyPairBounds
import Q484.JointCrystal.ManyPairRootField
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

theorem ManyStreamModels.of_pair_roots {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {K : Type} [Field K] [NumberField K]
    {Ω : Type} [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ] [IsGalois K Ω] [CharZero Ω] [IsAlgClosed Ω]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    {d : ℕ} (h₀ : Fin d ≃ Q484.CrystalFull.Letter ι)
    (A : Frame ℂ) (U : ι → Frame ℂ) (hA : A.det ≠ 0) (hU : ∀ i, (U i).det ≠ 0)
    {e : Words ι m} {initial : Set (Words ι m → ℤ)}
    {p b : ℕ} {j q : ℕ → ℕ} {P : ℕ → Finset ℕ} [∀ r, ∀ l : ↥(P r), Fact l.val.Prime]
    (hb : 0 < b)
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e (pairColumn m A U) initial (2*m) p b (d^(2*m)) r (j r) (q r) (P r))
    (primes : ∀ᶠ r in atTop, P r = primeWindowSet (window b r (j r)))
    (hk : 2 ≤ 2*m) (hchoose : b = 100*(d^(2*m))*(2*m))
    (d₀ exponent cc b₀ : ℕ) (hd₀ : 2*m+83 ≤ d₀) (he : 60*d₀ ≤ exponent)
    (n₀ D₀ d₁ : ℕ) (Q₀ F₀ : ℝ) (ξ : Type) [Fintype ξ]
    (ell : ∀ i, (E i).IsElliptic)
    (fw : ∀ M : IntermediateField K Ω, ∀ [NumberField M], Q484.Local.complexBallApproximation M) :
    let F := fun r => stageSystem (pairColumn m A U) initial (d^(2*m)) (level b (d^(2*m))) (cutoff b) r (j r)
    let N := fun r => (Q484.Main.sampledIndex (F r) (P r) (q r))^(2*m)
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    (∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
    ∀ (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (Words ι m → ZMod l.val))
      (h : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l)), ∀ᶠ r in atTop,
      ∀ [NeZero (N r)] (hq : q r ∣ N r) (hd : ∀ l : ↥(P r), l.val ∣ N r)
        (M : IntermediateField K Ω) [FiniteDimensional K M] [IsGalois K M]
        [NumberField M] [IsScalarTower ℚ K M] [Fintype (M ≃ₐ[K] M)],
        ∀ ζ : M, ζ^(N r) = 1 → algebraMap Ω ℂ ζ.val = Complex.exp (2 * Real.pi * Complex.I / N r) →
        Module.finrank K M ≤ N r ^ (1 + 4 * (Fintype.card ι + 1)) →
        unramifiedOutside K M (S ∪ (N r).primeFactors) →
        (Module.finrank ℚ M : ℝ) + rootDiscr M ≤
          divisionBoundConstant K S * (N r : ℝ) ^ (1 + 4 * (Fintype.card ι + 1) + 1) →
        ∀ ρ : (M ≃ₐ[K] M) →* CoordinateAut (Q484.CrystalFull.Letter ι) (N r),
        (∀ g : Ω ≃ₐ[K] Ω, ρ (g.restrictNormal M) = manyNodeLetterAct betti (N r) (NeZero.ne _) g) →
        (∀ (g : Ω ≃ₐ[K] Ω) x i t, manyNodeDecode betti (N r) (ρ (g.restrictNormal M) x) i t =
          torsionTranslate (N r) g (manyNodeDecode betti (N r) x i t)) →
        let act := (orderedTensor (ZMod (N r)) (Q484.CrystalFull.Letter ι) (2*m)).comp ρ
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
  intro F N W build
  let D := fun r => manyPairRootField K Ω (N r)
  refine ManyStreamModels.of_pair_bounds betti h₀ A U hA hU hb sel primes hk hchoose d₀ exponent cc
    b₀ hd₀ he n₀ D₀ d₁ Q₀ F₀ ξ ell ∅ (by simp) D 1 ?_ ?_
  · filter_upwards [sel] with r hs
    obtain ⟨_,_,_,_,_,hn,_⟩ := hs.sampling
    letI : NeZero (N r) := ⟨hn.ne'⟩
    exact manyPairRootCost K Ω (N r) ∅
  intro S _ pr B h
  filter_upwards [build S pr B h] with r data
  intro nz hq hd M fd gal nf tower fin le rank unram price ρ hρ decode act
  obtain ⟨ζ,hζ,hζ'⟩ := manyPairRootStandard K Ω (N r) M le
  exact ⟨fw M,data hq hd M ζ hζ hζ' rank unram price ρ hρ decode⟩

#print axioms ManyStreamModels.of_pair_roots
end Q484.JointCrystal
