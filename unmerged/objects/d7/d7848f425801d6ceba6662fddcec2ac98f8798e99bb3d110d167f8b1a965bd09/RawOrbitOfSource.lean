import Q484.QuantFull.SourceTorus
import Q484.QuantFull.RawOrbit
import Q484.ChartPhysical.MixedSourceGood
import Q484.MixedFull.ProductAnalytic
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology Classical
namespace Q484.QuantTheta
open Q484.ChartPhysical Q484.General Q484.OneEquation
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


open Q484.PositiveSection Q484.Mixed Q484.Division Q484.Spread Q484.Main Q484.Smooth
open scoped Matrix
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)
variable {F Ω : Type} [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L]
     [Fintype T] [DecidableEq T] {N : ℕ} [NeZero N]
local notation "Y" => FullGrid (Fin n ⊕ T) N
local notation "G" => Multiplicative (Fin l → ZMod N)
include hexp hD in
theorem rawOrbitOfSource
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (σ : L →ₐ[K] ℂ) (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hlab : ∀ w, vectorEmbedding E T (restrictPoints E.total (embeddingArrow σ))
      σ.toRingHom (vectorTower E T F L (label w)) =
      periodValue (complexProductExp (exp.comp basis.toLinearMap.toAddMonoidHom)) N w)
    (Q : vectorPoints E T F) (U : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (hQ : restrictPoints E.total (embeddingArrow σ) (vectorTower E T F L Q).1 = exp ((N:ℂ)⁻¹ • U))
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
    (hf : ∀ g : F ≃ₐ[K] F, vectorAct E T g (N • Q) = N • Q)
    (g : F ≃ₐ[K] F) (τ : F →ₐ[K] ℂ) (hτ : ∀ x, τ x = σ (algebraMap F L (g x)))
    (z₀ : Fin n ⊕ T → ℂ) (hz : ∀ i, z₀ (.inl i) = t U i)
    (hQT : ∀ r, Complex.exp (z₀ (.inr r) / N) = σ (algebraMap F L (Q.2.toMul r : F)))
    (q : MvPolynomial Σ₀ F) (a : T → ℤ)
    (J m ℓ R H bits : ℕ) (ε W : ℝ)
    (chart cut : Finset Y) (S : Set (Fin l → ℝ)) (eta rad bound : ℝ)
    (hchart : chart.card * R^40 ≤ Fintype.card Y) (hcut : cut.card * R^40 ≤ Fintype.card Y)
    (keep : ∀ y ∉ chart, mixedKeep C (fun j : Option (Fin dim) => (gridBlock Q label y (j.map e)).1))
    (heta : 0 < eta) (hr : 0 ≤ rad) (hbound : 1 ≤ bound)
    (balls : generatorBalls (mixedSourceGenerators (E := E) e ιe exp basis U C) S eta rad bound)
    (hε : (Fintype.card (JetIndex l J × Multiplicative Y):ℝ)*(1/2:ℝ)^bits ≤ ε)
    (hW : (2*(m:ℝ)^2+1)^l * 2^H ≤ W)
    (htube : ∀ y ∉ cut, 3 * eta ≤ Metric.infDist
      (Q484.FourierCut.gridPoint (mixedFlat ιe N y)) Sᶜ) :
    letI := vectorAction E T F
    let Ψ := LinearMap.toMatrix' (basis.trans t).symm.toLinearMap
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix z₀).submatrix ιe ιe)ᵀ
    let f := conjugatePolynomial τ.toRingHom q (mixedSourceGenerators (E := E) e ιe exp basis U C)
    let χ := fun x => Complex.exp (sourceTorusLinear ιe a z₀ x)
    let b := fun y : Y => letterCoeff q (mixedCoordinates e (mixedDirectionIndex e ιe)
      C D ((y.1.val : F) / N) (fun j => (gridBlock Q label y (j.map e)).1))
    let u := fun y : Y => torusJet (gridTorus label Q y) a (fun i => (gridWeight ιe a i : F))
    retainedJets S eta ℓ H bits J (symbolDirections M) (f * χ) →
    RawOrbit ιe label hi ho Q hf J m ℓ R g τ.toRingHom M
      (fun y => Q484.Mixed.jetConvolution (b y) (u y)) ε W := by
  intro act Ψ M f χ b u hret
  refine ⟨chart, cut, (fun y => mixedKeep C (fun j : Option (Fin dim) =>
    (gridBlock Q label y (j.map e)).1)), S, eta, H, bits, f * χ, hchart, hcut, hret, hε, hW,
    keep, htube, ?_⟩
  intro y hy hdist k _
  let c := Q484.FourierCut.gridPoint (mixedFlat ιe N (fullGridPerm label hi ho Q hf g y))
  let p := fun i => (c i : ℂ)
  obtain ⟨hs,hp⟩ := mixedSourceCenter e ιe exp basis σ label hlab Q U hQ hi ho hf g τ hτ y
  obtain ⟨ha,hsum⟩ := mixedSourceGood C hexp t D hD e ιe basis U Q label y hy τ q
    z₀ hz c hs hp heta hr hbound balls hdist
  have hphase := sourceTorusValue E (exp.comp basis.toLinearMap.toAddMonoidHom)
    (restrictPoints E.total (embeddingArrow σ)) σ.toRingHom label hlab ιe a z₀ Q hQT
    hi ho hf g τ.toRingHom hτ y
  have hχ : AnalyticAt ℂ χ p := ((sourceTorusLinear ιe a z₀).analyticAt p).cexp
  symm
  refine (div_eq_iff (Finset.prod_ne_zero_iff.mpr (fun i _ => ?_))).mpr ?_
  · exact_mod_cast (Nat.factorial_pos (k i)).ne'
  refine holoMultiDeriv_eq_coeff (fun i => τ (Q484.Mixed.jetConvolution (b y) (u y) i))
    (symbolDirections M) p (ha.mul hχ) ?_ k
  filter_upwards [hsum] with w hw
  exact Q484.Mixed.jetConvolution_hasSum τ.toRingHom (b y) (u y) w hw
    (sourceTorusSeries τ.toRingHom (gridTorus label Q y) ιe a z₀ (symbolDirections M) p
      (sourceTorusDirections ιe a Ψ z₀) hphase w)

#print axioms rawOrbitOfSource
end
end Q484.QuantTheta
