import Q484.HeightFull.ChosenTowerLabel
import Q484.HeightFull.ChosenTowerCoordActual
import Q484.HeightFull.ChosenGeneratorEnvelope
import Q484.HeightFull.SameCurveAugment
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Height Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
open Q484.Crystal Q484.CrystalFull Q484.Main Q484.Scales Filter
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

open Q484.Smooth
theorem rank61SingleGeneratorFees {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra L ℂ]
    (W : WeierstrassCurve K)
    (input : ∀ σ : K →+* ℂ, ∃ P, SignedPointPeriod (W.map σ) P)
    (hw1 : IsIntegral ℤ W.a₁) (hw2 : IsIntegral ℤ W.a₂)
    (hw3 : IsIntegral ℤ W.a₃) (hw4 : IsIntegral ℤ W.a₄)
    (hw6 : IsIntegral ℤ W.a₆) (r s₀ : ℕ)
    {A : AbelianVariety L} (Ext : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ Ext.total) (c : L) (k : Fin Ext.degree)
    (he : e ≫ projection (Fin 3) L = A.variety.hom) (a d : L)
    (image : Set.range e = ↑(vectorCubicSet a d))
    (g₂ : L) (data : MarkedArchClassical Ext e s c g₂)
    (deg : Ext.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ Ext.projection = standardMap A e i) :
    ∀ᶠ m : ℕ in atTop, let N := m^(2*r)
    ∀ [NeZero N] {F : Type} [Field F] [NumberField F] [Algebra K F]
      [Algebra L F] [DecidableEq F] (σ : F →ₐ[L] ℂ),
      let E := (W.baseChange F).toAffine
      ∀ (D : WeierstrassCurve.Affine F) [E.IsElliptic] [D.IsElliptic]
      (h1 : D.a₁ = 0) (h2 : D.a₂ = 0) (h3 : D.a₃ = 0)
      (h4 : D.a₄ = -E.c₄/48) (h6 : D.a₆ = -E.c₆/864)
      (aff : A.pointsOver F ≃+ D.Point)
      (compat : ∀ z x y h, aff z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
      (β : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)
      (root : ZMod N ≃+ killedBy N (Additive Fˣ)),
      let coord := chosenTowerCoord (N:=N) (F:=F) Ext e s c k
      ∀ {I : Type} [LinearOrder I] [Fintype I] [Fintype (Col I (PairIndex I))]
        [DecidableEq (Col I (PairIndex I))] {d D₁ : ℕ}
        (idx : Fin d ≃ SingleCol I (PairIndex I)) (f : Fin D₁ ≃ Col I (PairIndex I)),
      let pt := fun y : Fin d → ZMod N => chosenGeneratorPoint f (chosenTowerLabel Ext e β) coord
        (fun a => ((root a).val.toMul : F)) (Multiplicative.ofAdd (y ∘ idx.symm ∘ collapseCol ∘ f))
      (∀ y, jointEnvelope (K:=F) (fun z => ∃ i, pt y i = z)
        (Real.log ((12*N^4:ℕ):ℝ) + (smoothR m)^2)) ∧
      (∃ b : FinitePlace F → ℝ, (∀ v, 0 ≤ b v) ∧
        (∀ t, coefficientCost t b (fun _ => 0) ≤ Real.log ((12*N^4:ℕ):ℝ)) ∧
        ∀ (v : FinitePlace F) y i, v (pt y i) ≤ Real.exp (b v)) ∧
      (∀ (τ : F →+* ℂ) y i, ‖τ (pt y i)‖ ≤ Real.exp ((smoothR m)^2)) ∧
      ∀ {T : Type} [NormedField T] [IsUltrametricDist T] (τ : F →+* T) y i,
        ‖τ (pt y i)‖ ≤ ‖((12*N^4:ℕ):T)‖⁻¹ := by
  filter_upwards [chosenTowerCoordActual W input hw1 hw2 hw3 hw4 hw6 r s₀ Ext e s c k
    he a d image g₂ data deg hc hs] with m hm
  intro N nz F _ _ _ _ _ σ E D _ _ h1 h2 h3 h4 h6 aff compat β root coord I _ _ _ _ d₁ D₁ idx f pt
  obtain ⟨hroot,hc₁,ha,hn,_⟩ := hm σ D h1 h2 h3 h4 h6 aff compat β root
  have hA := Real.one_le_exp_iff.mpr hn
  let z := fun a => ((root a).val.toMul : F)
  let lift := fun y : Fin d₁ → ZMod N => Multiplicative.ofAdd (y ∘ idx.symm ∘ collapseCol ∘ f)
  obtain ⟨env,b,hb,hcost,hfin⟩ := chosenGeneratorEnvelope f (chosenTowerLabel Ext e β) coord z hroot hc₁ hA ha
  rw [Real.log_exp] at env
  exact ⟨fun y => env (lift y), ⟨b,hb,hcost,fun v y => hfin v (lift y)⟩,
    fun τ y => chosenGeneratorArch f (chosenTowerLabel Ext e β) coord z hroot τ hA (ha τ) (lift y),
    fun τ y => chosenGeneratorReceive f (chosenTowerLabel Ext e β) coord z hroot hc₁ τ (lift y)⟩
#print axioms rank61SingleGeneratorFees
end Q484.HeightFull