import Q484.ReceiveOrbit.PureMark
import Q484.ReceiveOrbit.PureProdSeries
import Q484.ReceiveOrbit.PureExp
import Q484.QuantFull.ExtraSeries
import Q484.QuantFull.AllGridRowsOfGood
import Q484.MixedFull.AllLiftedAnalyticRows
import Q484.ChartPhysical.MixedGridGood
import Q484.ChartPhysical.MixedGridCenter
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
    [NumberField K] [Normal K F] [Fintype T] [DecidableEq T] {N : ℕ} [NeZero N]
local notation "Y" => FullGrid (Fin n ⊕ T) N
local notation "G" => Multiplicative (Fin l → ZMod N)
include hexp hD in
theorem pureGridRows
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (σ : L →ₐ[K] ℂ) (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hlab : ∀ w, vectorEmbedding E T (restrictPoints E.total (embeddingArrow σ))
      σ.toRingHom (vectorTower E T F L (label w)) =
      periodValue (complexProductExp (exp.comp basis.toLinearMap.toAddMonoidHom)) N w)
    (hi : Function.Injective label) (ho : ∀ z, N • z = 0 → ∃ v, label v = z)
    (J m ℓ R order : ℕ) (ε W : ℝ) (q : Ω → MvPolynomial Σ₀ F) (χ : Ω → T → ℤ)
    (freq : Ω → Q484.CompareFull.BoundedFrequency l m)
    (P : Fin n → ρ → MvPolynomial ρ K)
    (hP : letI := (sectionConstants C).toAlgebra
          ∀ i j, aeval C.coord (P i j) = D i (C.coord j))
    (b : Fin n ⊕ T → ZMod N) (x : Fin n ⊕ T → ℤ) (φ : F →ₐ[K] ℂ)
    (chart cut : Finset Y) (S : Set (Fin l → ℝ)) (eta : ℝ) (H bits : ℕ) (rad bound : ℝ)
    (hchart : chart.card * R^40 ≤ Fintype.card Y) (hcut : cut.card * R^40 ≤ Fintype.card Y)
    (keep : ∀ y ∉ chart, mixedKeep C (fun j : Option (Fin dim) => (gridBlock 0 label y (j.map e)).1))
    (heta : 0 < eta) (hr : 0 ≤ rad) (hbound : 1 ≤ bound)
    (balls : generatorBalls (mixedGridGenerators (E := E) e ιe exp basis C) S eta rad bound)
    (hε : (Fintype.card (JetIndex l J × G):ℝ)*(1/2:ℝ)^bits ≤ ε)
    (hW : (2*(m:ℝ)^2+1)^l * 2^H ≤ W)
    (htube : ∀ y ∉ cut, 3 * eta ≤ Metric.infDist
      (Q484.FourierCut.gridPoint (fullGridEquiv _ N y ∘ ιe)) Sᶜ) :
    let Ψ := LinearMap.toMatrix' (basis.trans t).symm.toLinearMap
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix (fun i => (x i : ℂ))).submatrix ιe ιe)ᵀ
    let g := mixedGridGenerators (E := E) e ιe exp basis C
    let f := fun u => conjugatePolynomial φ.toRingHom
      (nodeDiscPoly order (discParameter ((fun i => (x i : F)) ∘ e))
        (nodeDerivativePolynomial (zeroWordD (mixedFullField (F := F) e P)) (q u))) g
    (∀ u, retainedJets S eta ℓ H bits J (symbolDirections M)
      (f u * markedTorusSymbol (markLinear ιe) (pureColumnLinear e ιe (freq u) + torusGridLinear ιe (χ u))
        (∑ r, (χ u r : ℂ) * (x (.inr r) : ℂ)) order)) →
    ∃ h : (Matrix (Fin l) (Fin l) (ZMod N))ˣ, ∀ u : Ω,
      AnalyticRow J m ℓ R φ.toRingHom (fun i => (x i : F)) h M (mixedOrder ιe N)
        (markAddEquiv b).toEquiv
        (fun y => Q484.Mixed.jetConvolution
          (fun j => mixedGridPolynomial e (mixedDirectionIndex e ιe) C D label y order
            (max J (∑ i, j i)) (q u) j)
          (fun j => MvPolynomial.C (torusJet (pureColumnValue e label y) (pureColumnFreq e ιe (freq u))
            (fun i => (pureColumnWeight e ιe (freq u) i : F)) j)))
        (fun y => y.1.val) (fun y => (label y.2.1).2.toMul)
        (χ u) (ιe.symm (.inl ())) (fun i => (gridWeight ιe (χ u) i : F)) order ε W := by
  intro Ψ M g f retained
  have hΨ : IsUnit Ψ.det := by
    let B := LinearMap.toMatrix' (basis.trans t).toLinearMap
    have h : B * Ψ = 1 := by
      unfold B Ψ
      rw [← LinearMap.toMatrix'_comp]
      have hid : (basis.trans t).toLinearMap.comp (basis.trans t).symm.toLinearMap = LinearMap.id := by
        apply LinearMap.ext
        intro z
        exact (basis.trans t).apply_symm_apply z
      rw [hid,LinearMap.toMatrix'_id]
    have hd := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one] at hd
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hd)
  let pol₀ := fun u y (j : Fin l → ℕ) => mixedGridPolynomial e (mixedDirectionIndex e ιe)
    C D label y order (max J (∑ i, j i)) (q u) j
  let extra := fun u y => torusJet (pureColumnValue e label y) (pureColumnFreq e ιe (freq u))
    (fun i => (pureColumnWeight e ιe (freq u) i : F))
  let pol := fun u y => Q484.Mixed.jetConvolution (pol₀ u y) (fun j => MvPolynomial.C (extra u y j))
  have he : (liftedJet K ιe).map (MvPolynomial.eval₂Hom (algebraMap K ℂ) (fun i => (x i : ℂ))) =
      (jetMatrix (fun i => (x i : ℂ))).submatrix ιe ιe := by
    rw [← jetFin_eval ιe (algebraMap ℚ ℂ)]
    ext i j
    exact eval₂_lift_rat K _ _
  have run := allLiftedAnalyticRows E (exp.comp basis.toLinearMap.toAddMonoidHom)
    (restrictPoints E.total (embeddingArrow σ)) σ.toRingHom label hlab (fun a => σ.commutes a)
    hi ho ιe Ψ hΨ J m ℓ R order ε W pol χ b x φ
  rw [he, Matrix.submatrix_mul_equiv] at run
  apply run
  intro aut₀ hσ p hp u
  let ψ := fun z => Complex.exp (pureColumnLinear e ιe (freq u) z)
  refine ⟨chart,cut,S,eta,H,bits,f u * ψ,hchart,hcut,?_,hε,hW,htube,?_⟩
  · unfold ψ
    rw [pureExpMarkedRow]
    exact retained u
  intro y hy hdist
  let c := Q484.FourierCut.gridPoint (fullGridEquiv _ N (torusCenterPerm p y) ∘ ιe)
  let point := fun i => (c i : ℂ)
  obtain ⟨hs,hp'⟩ := mixedGridCenter (E := E) e ιe exp basis σ label hlab aut₀ φ hσ p hp y
  obtain ⟨ha,hseries⟩ := mixedGridGood C hexp t D hD e ιe basis label y (keep y hy) φ (q u) P hP x order J
    c hs hp' heta hr hbound balls hdist
  have hphase := pureColumnValue_node (E := E) e ιe exp basis σ label hlab aut₀ φ hσ p hp y (freq u)
  refine ⟨ha.mul ((pureColumnLinear e ιe (freq u)).analyticAt point).cexp, ?_⟩
  filter_upwards [hseries] with ξ hξ
  have hz := extraConvolutionSeries φ.toRingHom (pureColumnValue e label y)
    (pureColumnFreq e ιe (freq u)) (pureColumnWeight e ιe (freq u)) (pureColumnLinear e ιe (freq u))
    (symbolDirections M) point (pureColumnDirections e ιe (freq u) Ψ (fun i => (x i : ℂ))) hphase ξ
    (fun j => eval (fun i => (x i : F)) (pol₀ u y j)) _ hξ
  unfold pol
  simp only [pureProdEval]
  exact hz
#print axioms pureGridRows
end
end Q484.QuantTheta
