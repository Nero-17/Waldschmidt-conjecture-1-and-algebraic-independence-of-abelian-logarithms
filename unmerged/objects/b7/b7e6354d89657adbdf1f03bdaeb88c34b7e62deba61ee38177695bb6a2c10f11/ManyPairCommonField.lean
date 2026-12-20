import Q484.JointCrystal.ManyRealCostOrdered
import Q484.JointCrystal.ManyPairRootField
import Q484.JointCrystal.ManyPairPoints
namespace Q484.JointCrystal
open Q484.General Q484.Upper Q484.CrystalFull Q484.Readout Q484.Stopping Q484.Height
open Q484.Division Q484.Crystal WeierstrassCurve.Affine
open scoped Classical
attribute [local instance] primeFact weierstrassAction
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem manyPairCommonField {ι : Type} [Fintype ι] [DecidableEq ι]
    {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [DecidableEq Ω]
    [Algebra Ω ℂ] [IsGalois K Ω] [CharZero Ω] [IsAlgClosed Ω]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    (ell : ∀ i, (E i).IsElliptic) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧
    ∀ (N : ℕ) [NeZero N],
    ∃ (M : IntermediateField K Ω) (_ : FiniteDimensional K M) (_ : IsGalois K M)
      (_ : NumberField M) (_ : IsScalarTower ℚ K M) (_ : Fintype (M ≃ₐ[K] M)),
      Module.finrank K M ≤ N ^ (1 + 4 * (Fintype.card ι + 1)) ∧
      unramifiedOutside K M (S ∪ N.primeFactors) ∧
      (Module.finrank ℚ M : ℝ) + rootDiscr M ≤
        divisionBoundConstant K S * (N : ℝ) ^ (1 + 4 * (Fintype.card ι + 1) + 1) ∧
      (∃ ζ : M, ζ^N = 1 ∧ algebraMap Ω ℂ ζ.val = Complex.exp (2 * Real.pi * Complex.I / N)) ∧
      ∃ ρ : (M ≃ₐ[K] M) →* CoordinateAut (Q484.CrystalFull.Letter ι) N,
      (∀ g : Ω ≃ₐ[K] Ω, ρ (g.restrictNormal M) = manyNodeLetterAct betti N (NeZero.ne _) g) ∧
      (∀ (g : Ω ≃ₐ[K] Ω) x i j, manyNodeDecode betti N (ρ (g.restrictNormal M) x) i j =
        torsionTranslate N g (manyNodeDecode betti N x i j)) ∧
      (∀ i, ∀ x : killedBy N ((E i).baseChange Ω).Point,
        ∃ p : killedBy N ((E i).baseChange M).Point,
          Point.map (W' := E i) (IsScalarTower.toAlgHom K M Ω) p.val = x.val) ∧
      ∀ {d : ℕ} (h : Fin d ≃ Q484.CrystalFull.Letter ι),
        ∃ P : (Fin d → ZMod N) → ManyNodePoints E M N,
          (∀ y i j, Point.map (W' := E i) (IsScalarTower.toAlgHom K M Ω) (P y i j).val =
            (manyNodeDecode betti N (y ∘ h.symm) i j).val) ∧
          ∀ (g : M ≃ₐ[K] M) y i j,
            let U := manyNodeBoxMatrix N h (ρ g)
            P (curveBoxTransport U.val U.isUnit y) i j = torsionTranslate N g (P y i j) := by
  obtain ⟨S,_,pr,run⟩ := many_real_cost_ordered betti ell ∅ (by simp)
  refine ⟨S,pr,?_⟩
  intro N _
  obtain ⟨hd,hu⟩ := manyPairRootCost K Ω N ∅
  obtain ⟨M,fd,gal,nf,tower,fin,le,deg,unram,price,_,ρ,hρ,decode,_⟩ :=
    run N (manyPairRootField K Ω N) 1 hd hu
  refine ⟨M,fd,gal,nf,tower,fin,deg,unram,price,manyPairRootStandard K Ω N M le,ρ,hρ,decode,?_,?_⟩
  · exact manyPairDescend betti N M ρ decode
  · intro d h
    exact manyPairPoints betti N M ρ decode h
#print axioms manyPairCommonField
end Q484.JointCrystal
