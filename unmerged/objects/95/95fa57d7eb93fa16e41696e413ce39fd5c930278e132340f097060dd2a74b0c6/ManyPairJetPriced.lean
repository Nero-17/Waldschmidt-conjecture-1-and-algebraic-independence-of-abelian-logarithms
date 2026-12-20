import Q484.JointCrystal.ManyPairJetIdealScale
import Q484.JointCrystal.ManyPairJetTorsion
namespace Q484.JointCrystal
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division IsDedekindDomain
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 4300000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
open Q484.Height.SigmaPeriods Q484.Height Q484.Crystal WeierstrassCurve.Affine Real
variable {K : Type} [Field K] [NumberField K]

open Q484.Scales Filter Finset

open Q484.Smooth Q484.HeightGrid
theorem manyPairJetPriced {S : Type} [Fintype S] [DecidableEq S] {d : ℕ} (h : Fin d ≃ Q484.CrystalFull.Letter S) (n : ℕ) (M : Option S → ManyNodeVectorModel K)
    (g₂ g₃ : Option S → K) {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ) (a c : ℝ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let T := precision a m (Δ i) * smoothR m^c
    let N := m^(2*n)
    let W := fun i => markedShort (g₂ i) (g₃ i)
    ∀ [NeZero N] {F G : Type} [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
      [he : ∀ i, ((W i).baseChange F).IsElliptic]
      (β : ∀ i, killedBy N ((M i).A.pointsOver F) ≃+ ZMod N × ZMod N)
      (φ : ∀ i, (M i).A.pointsOver F →+ Point ((W i).baseChange F))
      (inj : ∀ i, Function.Injective (φ i))
      (compat : ∀ i z x y h, φ i z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ (M i).e ⁻¹ᵁ U K 2, pivotRatios (M i).e 2 z hy = ![x,y,1])
      (q : ∀ i, killedBy N ((W i).baseChange F).Point → killedBy N ((M i).A.pointsOver F))
      (hq : ∀ i p, φ i (q i p).val = p.val)
      (P : G → ManyNodePoints W F N),
    let labels := fun _ : Option S × Fin 2 => Empty
    let pt := fun y => point (manyPairValid P y) (manyPairValues P (manyPairVectorFamily M W β q P) y)
    ∀ {V A : Type} (lift : S × Fin 5 → V)
      (f : A → MvPolynomial (Unit × Q484.Height.MarkedProjection.P labels) K)
      (D J : ℕ) (I : Ideal (𝓞 F)) (price : ℝ),
      price ≤ T → (D:ℝ) ≤ T → (J:ℝ) ≤ T →
      I ≠ ⊥ → normalizedLogNorm I ≤ price → (∀ u, (f u).totalDegree ≤ D) →
      (∀ u r, IdealClears I (algebraMap K F ((f u).coeff r))) →
      ∃ L : Ideal (𝓞 F), L ≠ ⊥ ∧
        normalizedLogNorm L ≤ precision a m (Δ i) * smoothR m^(c+135) ∧
        ∀ u y k, (∑ i,k i) ≤ J → gridIdealClear L
          (manyPairSymbolicJet (denom labels) (manyPairSymbolicW h lift F (fun i => g₂ i.1))
            f (pt y) u k) := by
  obtain ⟨e,C,_,run⟩ := manyPairJetTorsion h n M g₂ g₃
  filter_upwards [scale.m_top.eventually run,manyPairJetIdealScale scale a c e C] with i finite bound
  intro m T N W nz F G _ _ _ _ he β φ inj compat q hq P labels pt V A lift f D J I price hprice hD hJ hi hp hd hf
  obtain ⟨L,nzL,hn,clear⟩ := finite β φ inj compat q hq P lift f D J I price hi hp hd hf
  exact ⟨L,nzL,hn.trans (bound hprice hD hJ),clear⟩

#print axioms manyPairJetPriced
end Q484.JointCrystal

