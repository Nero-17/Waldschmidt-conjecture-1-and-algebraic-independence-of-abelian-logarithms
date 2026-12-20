import Q484.JointCrystal.ManyPairCommonField
import Q484.JointCrystal.ManyPairCommonRef
import Q484.JointCrystal.ManyPairPrice
open Filter
namespace Q484.JointCrystal
open Q484.General Q484.Upper Q484.CrystalFull Q484.Readout Q484.Stopping Q484.Height
open Q484.Division Q484.Crystal WeierstrassCurve.Affine
open scoped Classical
attribute [local instance] primeFact weierstrassAction
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem manyPairCommonPriced {ι : Type} [Fintype ι] [DecidableEq ι]
    {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [DecidableEq Ω]
    [Algebra Ω ℂ] [IsGalois K Ω] [CharZero Ω] [IsAlgClosed Ω]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    (ell : ∀ i, (E i).IsElliptic) (k : ℕ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧
    ∀ᶠ m : ℕ in atTop, let N := m^k
    let degree := k*(1 + 4 * (Fintype.card ι + 1) + 1)+1
    ∀ [NeZero N],
    ∃ (M : IntermediateField K Ω) (_ : FiniteDimensional K M) (_ : IsGalois K M)
      (_ : NumberField M) (_ : IsScalarTower ℚ K M) (_ : Fintype (M ≃ₐ[K] M)),
      Module.finrank K M ≤ N ^ (1 + 4 * (Fintype.card ι + 1)) ∧
      unramifiedOutside K M (S ∪ N.primeFactors) ∧
      (Module.finrank ℚ M : ℝ) + rootDiscr M ≤
        divisionBoundConstant K S * (N : ℝ) ^ (1 + 4 * (Fintype.card ι + 1) + 1) ∧
      Module.finrank ℚ M ≤ m^degree ∧
      |(NumberField.discr M : ℝ)| ≤ ((m : ℝ)^degree)^(Module.finrank ℚ M) ∧
      (∃ ζ : M, ζ^N = 1 ∧ algebraMap Ω ℂ ζ.val = Complex.exp (2 * Real.pi * Complex.I / N)) ∧
      ∃ ρ : (M ≃ₐ[K] M) →* CoordinateAut (Q484.CrystalFull.Letter ι) N,
      (∀ g : Ω ≃ₐ[K] Ω, ρ (g.restrictNormal M) = manyNodeLetterAct betti N (NeZero.ne _) g) ∧
      (∀ (g : Ω ≃ₐ[K] Ω) x i j, manyNodeDecode betti N (ρ (g.restrictNormal M) x) i j =
        torsionTranslate N g (manyNodeDecode betti N x i j)) ∧
    ∃ ρref : (M ≃ₐ[K] M) →* CoordinateAut (Q484.CrystalFull.Letter ι) N,
      (∀ g : Ω ≃ₐ[K] Ω, ρref (g.restrictNormal M) =
        manyNodeLetterAct (fun _ : Option ι => betti none) N (NeZero.ne N) g) ∧
      ∀ (g : Ω ≃ₐ[K] Ω) x i t,
        manyNodeDecode (fun _ : Option ι => betti none) N (ρref (g.restrictNormal M) x) i t =
          torsionTranslate N g (manyNodeDecode (fun _ : Option ι => betti none) N x i t) := by
  obtain ⟨S,pr,run⟩ := manyPairCommonField betti ell
  refine ⟨S,pr,?_⟩
  filter_upwards [manyPairPrice k (1 + 4 * (Fintype.card ι + 1) + 1)
    (divisionBoundConstant K S)] with m hm
  intro N degree nz
  obtain ⟨M,fd,gal,nf,tower,fin,deg,unram,price,root,ρ,hρ,decode,_⟩ := run N
  obtain ⟨bound,disc⟩ := hm M price
  exact ⟨M,fd,gal,nf,tower,fin,deg,unram,price,bound,disc,root,ρ,hρ,decode,
    manyPairCommonRef betti N M ρ decode⟩
#print axioms manyPairCommonPriced
end Q484.JointCrystal
