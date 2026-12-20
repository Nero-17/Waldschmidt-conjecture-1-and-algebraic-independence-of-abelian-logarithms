import Q484.QuantFull.PureTowerSourceJet
import Q484.QuantFull.SourceApproxRow
import Q484.QuantFull.ExtraSeries
import Q484.QuantFull.PureColumnSource
import Q484.QuantFull.SourceDivision
import Q484.QuantFull.RawOrbitOfSource
import Q484.Quant.Galois
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology Classical
namespace Q484.QuantTheta
open Q484.ChartPhysical Q484.General 
open Q484.Readout Q484.ReceivingFull
open Q484.Geometry Q484.Arch Q484.TangentBase
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} (hexp : complexExponential E exp)
    {n : ℕ} (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ]
      (Fin n → ℂ))
    (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
    (hD : ∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
      ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
        sectionValue C.U (D i s) y.toMul.left hy)

open Q484.Local
set_option maxHeartbeats 2400000

open MvPolynomial
variable {dim l : ℕ} {T : Type} (e : Fin dim ≃ Fin n ⊕ T)
    (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (s : ℂ) (z : Fin n ⊕ T → ℂ)
local notation "i₀" => (h.symm (Sum.inl ()))

open Q484.FourierCut
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
local notation "Σ₀" => Unit ⊕ (Option (Fin dim) × ρ)


open Q484.Mixed Q484.Division Q484.Spread Q484.Main Q484.Smooth
open scoped Matrix
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)
variable {F Ω : Type} [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L]
     [Fintype T] [DecidableEq T] {N : ℕ} [NeZero N]
local notation "Y" => FullGrid (Fin n ⊕ T) N
local notation "G" => Multiplicative (Fin l → ZMod N)
include hexp hD in
theorem pureTowerRow [NumberField K] [NumberField F] [Algebra L ℂ] [IsScalarTower K L ℂ]
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (σ₀ : F →ₐ[ℚ] ℂ) (hσ₀ : ∀ x, σ₀ x = algebraMap L ℂ (algebraMap F L x)) (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hlab : ∀ w, vectorEmbedding E T (towerPoints K L ℂ E.total)
      (algebraMap L ℂ) (vectorTower E T F L (label w)) =
      periodValue (complexProductExp (exp.comp basis.toLinearMap.toAddMonoidHom)) N w)
    (Q : vectorPoints E T F) (U : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
    (hf : ∀ g : F ≃ₐ[K] F, vectorAct E T g (N • Q) = N • Q)
    (w : T → ℂ) {m : ℕ} (freq : Q484.CompareFull.BoundedFrequency l m)
    (hdiv : vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
      (vectorTower E T F L Q) = complexProductExp (exp.comp basis.toLinearMap.toAddMonoidHom)
        ((N : ℂ)⁻¹ • Sum.elim (basis.symm U) (complexTorusFrame.symm w)))
    (q : MvPolynomial Σ₀ F) (a : T → ℤ)
    (S : Set (Fin l → ℝ)) (eta rad bound : ℝ)
    (heta : 0 < eta) (hr : 0 ≤ rad) (hbound : 1 ≤ bound)
    (balls : generatorBalls (mixedSourceGenerators (E := E) e ιe exp basis U C) S eta rad bound)
    (y : Y) (hy : mixedKeep C (fun j : Option (Fin dim) => (gridBlock Q label y (j.map e)).1))
    (hdist : 3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (mixedFlat ιe N y)) Sᶜ)
    {J : ℕ} {r B ε δ : ℝ} (hr₀ : 0 < r) (hB : 1 ≤ B) (hδ : ε * B^J ≤ δ) :
    let z₀ := Sum.elim (t U) w
    let Ψ := LinearMap.toMatrix' (basis.trans t).symm.toLinearMap
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix z₀).submatrix ιe ιe)ᵀ
    let f := conjugatePolynomial σ₀.toRingHom q (mixedSourceGenerators (E := E) e ιe exp basis U C)
    let ψ := fun x => Complex.exp (pureColumnLinear e ιe freq x)
    let χ := fun x => Complex.exp (sourceTorusLinear ιe a z₀ x)
    let b := fun y : Y => letterCoeff q (mixedCoordinates e (mixedDirectionIndex e ιe)
      C D ((y.1.val : F) / N) (fun j => (gridBlock Q label y (j.map e)).1))
    let extra := torusJet (pureColumnValue e label y) (pureColumnFreq e ιe freq)
      (fun i => (pureColumnWeight e ιe freq i : F))
    let u := fun y : Y => torusJet (gridTorus label Q y) a (fun i => (gridWeight ιe a i : F))
    let x := fun i => (Q484.FourierCut.gridPoint (mixedFlat ιe N y) i : ℂ)
    (∀ i, (J : ℝ)*‖symbolDirections M i‖ ≤ r*B) →
    r ≤ rad →
    (∀ z ∈ Metric.closedBall x r, ‖f z * Complex.exp ((pureColumnLinear e ιe freq +
      sourceTorusLinear ιe a z₀) z) - Complex.exp (sourceModeLinear freq z)‖ ≤ ε) →
    ∀ k : Fin l → ℕ, (∑ i, k i) < J →
      ‖σ₀ (Q484.Mixed.jetConvolution (Q484.Mixed.jetConvolution (b y) extra) (u y) k) -
        mixedMode ιe M freq y k‖ ≤ δ := by
  letI := vectorAction E T F
  intro z₀ Ψ M f ψ χ b extra u x hv hrr he
  refine sourceApproxRow ιe M freq y (f * ψ * χ)
    (fun k => σ₀ (Q484.Mixed.jetConvolution (Q484.Mixed.jetConvolution (b y) extra) (u y) k))
    hr₀ hB hv hδ ?_ ?_ ?_
  · intro z hz
    have hl := balls (Q484.FourierCut.gridPoint (mixedFlat ιe N y))
      (lt_of_lt_of_le (by linarith : eta < 3 * eta) hdist)
    have ha : AnalyticAt ℂ f z := (polyBall σ₀.toRingHom q _ le_rfl hbound hl.1 hl.2).1 z
      (Metric.closedBall_subset_closedBall hrr hz)
    exact (ha.mul ((pureColumnLinear e ιe freq).analyticAt z).cexp).mul
      ((sourceTorusLinear ιe a z₀).analyticAt z).cexp
  · intro z hz
    simpa only [Pi.mul_apply, ψ, χ, ContinuousLinearMap.add_apply, Complex.exp_add, mul_assoc]
      using he z hz
  · intro k _
    have hj := pureTowerSourceJet C hexp t D hD e ιe basis σ₀ hσ₀ label hlab Q U hi ho hf 1 w
      freq hdiv q a S eta rad bound heta hr hbound balls y hy k
    rw [map_one] at hj
    exact hj hdist

#print axioms pureTowerRow
end
end Q484.QuantTheta
