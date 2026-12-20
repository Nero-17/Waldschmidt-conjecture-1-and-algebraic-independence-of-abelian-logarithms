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
theorem pureTowerSourceJet [NumberField K] [NumberField F] [Algebra L ℂ] [IsScalarTower K L ℂ]
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (σ₀ : F →ₐ[ℚ] ℂ) (hσ₀ : ∀ x, σ₀ x = algebraMap L ℂ (algebraMap F L x)) (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hlab : ∀ w, vectorEmbedding E T (towerPoints K L ℂ E.total)
      (algebraMap L ℂ) (vectorTower E T F L (label w)) =
      periodValue (complexProductExp (exp.comp basis.toLinearMap.toAddMonoidHom)) N w)
    (Q : vectorPoints E T F) (U : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
    (hf : ∀ g : F ≃ₐ[K] F, vectorAct E T g (N • Q) = N • Q)
    (g : F ≃ₐ[K] F) (w : T → ℂ) {m : ℕ} (freq : Q484.CompareFull.BoundedFrequency l m)
    (hdiv : vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
      (vectorTower E T F L Q) = complexProductExp (exp.comp basis.toLinearMap.toAddMonoidHom)
        ((N : ℂ)⁻¹ • Sum.elim (basis.symm U) (complexTorusFrame.symm w)))
    (q : MvPolynomial Σ₀ F) (a : T → ℤ)
    (S : Set (Fin l → ℝ)) (eta rad bound : ℝ)
    (heta : 0 < eta) (hr : 0 ≤ rad) (hbound : 1 ≤ bound)
    (balls : generatorBalls (mixedSourceGenerators (E := E) e ιe exp basis U C) S eta rad bound)
    (y : Y) (hy : mixedKeep C (fun j : Option (Fin dim) => (gridBlock Q label y (j.map e)).1))
    (k : Fin l → ℕ) :
    letI := vectorAction E T F
    let moved := fullGridPerm label hi ho Q hf g y
    3 * eta ≤ Metric.infDist (Q484.FourierCut.gridPoint (mixedFlat ιe N moved)) Sᶜ →
    let z₀ := Sum.elim (t U) w
    let Ψ := LinearMap.toMatrix' (basis.trans t).symm.toLinearMap
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix z₀).submatrix ιe ιe)ᵀ
    let f := conjugatePolynomial (Q484.Quant.orbitEmbedding σ₀ g).toRingHom q (mixedSourceGenerators (E := E) e ιe exp basis U C)
    let ψ := fun x => Complex.exp (pureColumnLinear e ιe freq x)
    let χ := fun x => Complex.exp (sourceTorusLinear ιe a z₀ x)
    let b := fun y : Y => letterCoeff q (mixedCoordinates e (mixedDirectionIndex e ιe)
      C D ((y.1.val : F) / N) (fun j => (gridBlock Q label y (j.map e)).1))
    let extra := torusJet (pureColumnValue e label y) (pureColumnFreq e ιe freq)
      (fun i => (pureColumnWeight e ιe freq i : F))
    let u := fun y : Y => torusJet (gridTorus label Q y) a (fun i => (gridWeight ιe a i : F))
    (Q484.Quant.orbitEmbedding σ₀ g) (Q484.Mixed.jetConvolution (Q484.Mixed.jetConvolution (b y) extra) (u y) k) =
      holoMultiDeriv (symbolDirections M) k (f * ψ * χ)
        (fun i => (Q484.FourierCut.gridPoint (mixedFlat ιe N moved) i : ℂ)) /
          ∏ i, ((k i).factorial : ℂ) := by
  letI := vectorAction E T F
  let σ := IsScalarTower.toAlgHom K L ℂ
  let τ := (σ.comp (IsScalarTower.toAlgHom K F L)).comp g.toAlgHom
  have ht : τ.toRingHom = (Q484.Quant.orbitEmbedding σ₀ g).toRingHom := by
    ext x
    exact (hσ₀ (g x)).symm
  obtain ⟨hQ, hQT⟩ := sourceDivision (N := N) exp basis σ Q U w hdiv
  intro moved hdist z₀ Ψ M f ψ χ b extra u
  let c := Q484.FourierCut.gridPoint (mixedFlat ιe N moved)
  let p := fun i => (c i : ℂ)
  have hτ : ∀ x, τ x = σ (algebraMap F L (g x)) := fun _ => rfl
  have hc := mixedSourceCenter e ιe exp basis σ label hlab Q U hQ hi ho hf g τ hτ y
  obtain ⟨hs,hp⟩ := hc
  obtain ⟨ha,hsum⟩ := mixedSourceGood C hexp t D hD e ιe basis U Q label y hy τ q
    z₀ (fun _ => rfl) c hs hp heta hr hbound balls hdist
  have hphase := sourceTorusValue E (exp.comp basis.toLinearMap.toAddMonoidHom)
    (restrictPoints E.total (embeddingArrow σ)) σ.toRingHom label hlab ιe a z₀ Q hQT
    hi ho hf g τ.toRingHom hτ y
  have hpure := pureColumnSource E (exp.comp basis.toLinearMap.toAddMonoidHom)
    (restrictPoints E.total (embeddingArrow σ)) σ.toRingHom label hlab e ιe freq Q
    hi ho hf g τ.toRingHom hτ y
  have hψ : AnalyticAt ℂ ψ p := ((pureColumnLinear e ιe freq).analyticAt p).cexp
  have hχ : AnalyticAt ℂ χ p := ((sourceTorusLinear ιe a z₀).analyticAt p).cexp
  unfold f
  rw [← ht]
  change τ (Q484.Mixed.jetConvolution (Q484.Mixed.jetConvolution (b y) extra) (u y) k) = _
  symm
  refine (div_eq_iff (Finset.prod_ne_zero_iff.mpr (fun i _ => ?_))).mpr ?_
  · exact_mod_cast (Nat.factorial_pos (k i)).ne'
  refine holoMultiDeriv_eq_coeff (fun i => τ (Q484.Mixed.jetConvolution (Q484.Mixed.jetConvolution (b y) extra) (u y) i))
    (symbolDirections M) p ((ha.mul hψ).mul hχ) ?_ k
  filter_upwards [hsum] with w hw
  have hw' := extraConvolutionSeries τ.toRingHom (pureColumnValue e label y)
    (pureColumnFreq e ιe freq) (pureColumnWeight e ιe freq) (pureColumnLinear e ιe freq)
    (symbolDirections M) p (pureColumnDirections e ιe freq Ψ z₀) hpure w (b y) _ hw
  exact Q484.Mixed.jetConvolution_hasSum τ.toRingHom (Q484.Mixed.jetConvolution (b y) extra) (u y) w hw'
    (sourceTorusSeries τ.toRingHom (gridTorus label Q y) ιe a z₀ (symbolDirections M) p
      (sourceTorusDirections ιe a Ψ z₀) hphase w)

#print axioms pureTowerSourceJet
end
end Q484.QuantTheta
