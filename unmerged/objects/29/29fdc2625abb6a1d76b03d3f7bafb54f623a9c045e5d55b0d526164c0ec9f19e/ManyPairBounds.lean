import Q484.JointCrystal.ManyPairConjugateStream
import Q484.JointCrystal.ManyPairInverse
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

theorem ManyStreamModels.of_pair_bounds {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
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
    (hk : 2 ≤ 2*m) (hchoose : b = 100*(d^(2*m))*(2*m))
    (d₀ exponent cc b₀ : ℕ) (hd₀ : 2*m+83 ≤ d₀) (he : 60*d₀ ≤ exponent)
    (n₀ D₀ d₁ : ℕ) (Q₀ F₀ : ℝ) (ξ : Type) [Fintype ξ]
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
  obtain ⟨B₀,inv,hB₀,hAM,hM,hInv⟩ := manyPairInverse h₀ A U hA hU m
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (h₀.symm (none,0,0)).isLt
  let C := ((d₀+6:ℕ):ℝ)+1+0+((2*m:ℕ):ℝ)+70+((b₀:ℝ)+1)+1+20
  have hx : 3*(10*(2*(d₀:ℝ)))+4 ≤ ((exponent+135:ℕ):ℝ) := by
    exact_mod_cast (show 3*(10*(2*d₀))+4 ≤ exponent+135 by omega)
  have hz : 2*(((2*m:ℕ):ℝ)+65) ≤ 2*(d₀:ℝ) := by
    exact_mod_cast (show 2*(2*m+65) ≤ 2*d₀ by omega)
  have hz' : ((d₀+10:ℕ):ℝ) ≤ 10*(2*(d₀:ℝ)) := by
    exact_mod_cast (show d₀+10 ≤ 10*(2*d₀) by omega)
  exact ManyStreamModels.of_pair_conjugate betti h₀ A U hA hU hb sel primes hk
    (a:=1/(b:ℝ)) (by positivity) hchoose rfl C (2*d₀) d₀ exponent cc (by omega)
    (by omega) hx hz hz' hd (by unfold windowPhysicalDegree; omega) (by omega)
    B₀ hB₀ (by omega) (T₀:=0) le_rfl b₀ le_rfl n₀ D₀ d₁ Q₀ F₀ ξ inv hAM hM hInv ell S₀ hs₀ D u

#print axioms ManyStreamModels.of_pair_bounds
end Q484.JointCrystal
