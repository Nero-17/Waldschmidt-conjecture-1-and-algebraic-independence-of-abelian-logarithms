import Q484.SignedFull.ActualPhaseFixed
import Q484.SignedFull.ActualPhaseGrid
import Q484.HeightFull.ReceiveSignedSite
import Q484.SignedFull.UniformRealized
import Q484.QuantFull.AllGridRows
import Q484.SignedFull.ActualPhase
open Q484.Crystal Q484.Signed Q484.TraceNext CategoryTheory AlgebraicGeometry Filter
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
variable {F : Type} [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L]
    [NumberField K] [Normal K F] [Fintype T] [DecidableEq T] {m k : ℕ} [NeZero (m^k)]
open Q484.CompareFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral
open Q484.Scales Q484.Corners Q484.Compression Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
local notation "N" => (m^k)
local notation "J" => jetOrder m
local notation "R" => ⌊smoothR m⌋₊
local notation "Ω" => ((Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊) × BoundedFrequency l m)
local notation "Y" => FullGrid (Fin n ⊕ T) N
local notation "G" => Multiplicative (Fin l → ZMod N)
include hexp hD in
theorem actualPhaseAction
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (σ : L →ₐ[K] ℂ) (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hlab : ∀ w, vectorEmbedding E T (restrictPoints E.total (embeddingArrow σ))
      σ.toRingHom (vectorTower E T F L (label w)) =
      periodValue (complexProductExp (exp.comp basis.toLinearMap.toAddMonoidHom)) N w)
    (hi : Function.Injective label) (ho : ∀ z, N • z = 0 → ∃ v, label v = z)
    (ℓ order : ℕ) (δ budget accuracy cost loss : ℝ) (power : ℕ) (q : Ω → MvPolynomial Σ₀ F) (χ : Ω → T → ℤ)
    (P : Fin n → ρ → MvPolynomial ρ K)
    (hP : letI := (sectionConstants C).toAlgebra
          ∀ i j, aeval C.coord (P i j) = D i (C.coord j))
    (b : Fin n ⊕ T → ZMod N)
    [NumberField F] [IsScalarTower ℚ K F]
    {I₀ J₀ : Type} (row col : J₀ → I₀) (scale : ℕ) (idx : Fin n ⊕ T → Option (MarkIndex I₀ J₀))
    {L₀ : ℕ} (i : MarkParam I₀ J₀ → Fin L₀)
    (τ : F →ₐ[ℚ] ℂ) (gal : F ≃ₐ[K] F) (hτ : ∀ a : K, τ (algebraMap K F a) = algebraMap K ℂ a)
    (hστ : ∀ z : F, τ z = σ (algebraMap F L z))
    (ζ : F) (char₀ : G → G →* Fˣ)
    (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1)
    (hc : Function.Injective char₀)
    (hv : ∀ x y, (char₀ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (origin : (Fin k → Fin l) → K)
    (hh : ∀ i, ‖algebraMap K ℂ (origin i)‖ ≤ (m:ℝ)^power)
    (hl : 0 < ℓ) (hs : 1 ≤ smoothR m)
    (hn : ℓ * R ^ 40 ≤ N) (ha : (2:ℝ)^30 * (2*l+2:ℕ) ≤ budget)
    (hm : ℓ ≤ m^2)
    (hside : (3 * (ℓ * R ^ 40) : ℕ) ≤ (m:ℝ)*δ^(2*exponent l k)*(smoothR m)^cost)
    (chart cut : Finset Y) (S : Set (Fin l → ℝ)) (eta : ℝ) (H bits : ℕ) (rad bound : ℝ)
    (hchart : chart.card * R^40 ≤ Fintype.card Y) (hcut : cut.card * R^40 ≤ Fintype.card Y)
    (keep : ∀ y ∉ chart, mixedKeep C (fun j : Option (Fin dim) => (gridBlock 0 label y (j.map e)).1))
    (heta : 0 < eta) (hr : 0 ≤ rad) (hbound : 1 ≤ bound)
    (balls : generatorBalls (mixedGridGenerators (E := E) e ιe exp basis C) S eta rad bound)
    (hε : (Fintype.card (JetIndex l J × G):ℝ)*(1/2:ℝ)^bits ≤ (2:ℝ)^(-((m:ℝ)*δ^(2*exponent l k)*(smoothR m)^(max (loss+3) accuracy + 4))))
    (hW : (2*(m:ℝ)^2+1)^l * 2^H ≤ (2:ℝ)^((m:ℝ)*δ^(2*exponent l k)*(smoothR m)^cost))
    (htube : ∀ y ∉ cut, 3 * eta ≤ Metric.infDist
      (Q484.FourierCut.gridPoint (fullGridEquiv _ N y ∘ ιe)) Sᶜ) :
    let x := signedSite row col scale idx i
    let φ : F →ₐ[K] ℂ := { (orbitEmbedding τ gal).toRingHom with
      commutes' := fun a => by
        change τ (gal (algebraMap K F a)) = _
        rw [gal.commutes, hτ] }
    let Ψ := LinearMap.toMatrix' (basis.trans t).symm.toLinearMap
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix (fun i => (x i : ℂ))).submatrix ιe ιe)ᵀ
    let g := mixedGridGenerators (E := E) e ιe exp basis C
    let f := fun u => conjugatePolynomial φ.toRingHom
      (nodeDiscPoly order (discParameter ((fun i => (x i : F)) ∘ e))
        (nodeDerivativePolynomial (zeroWordD (mixedFullField (F := F) e P)) (q u))) g
    (∀ u, retainedJets S eta ℓ H bits J (symbolDirections M)
      (f u * markedTorusSymbol (markLinear ιe) (torusGridLinear ιe (χ u))
        (∑ r, (χ u r : ℂ) * (x (.inr r) : ℂ)) order)) →
    ∀ (V : Matrix (Fin l) (Fin l) ℂ), V * M = 1 →
    (∀ i j, ‖M i j‖ ≤ (m:ℝ)^power) → (∀ i j, ‖V i j‖ ≤ (m:ℝ)^power) →
    let pol := fun (u : Ω) y (j : Fin l → ℕ) => mixedGridPolynomial e (mixedDirectionIndex e ιe)
      C D label y order (max J (∑ i, j i)) (q u) j
    let w := fun u i => (gridWeight ιe (χ u) i : F)
    let jet := fun u (y : Y) => correctedTorusJet (Fin n) y.1.val N (label y.2.1).2.toMul
      (χ u) (ιe.symm (.inl ())) (markedWeight (Fin n) (χ u) (ιe.symm (.inl ())) (w u)) order
    let p := Equiv.prodCongr (Equiv.refl (JetIndex l J)) (mixedOrder ιe N)
    let raw := fun u => productJet J (fun y => jetConvolution (pol u y) (jet u y))
    let op := fun u => waveShear (productPerm l J (markAddEquiv b).toEquiv) (raw u)
    let left := fun r u => ((op (r,u)).map (eval (fun a => (x a : F)))).submatrix p p
    ∃ a : (Matrix (Fin l) (Fin l) (ZMod N))ˣ,
      (∃ π : Equiv.Perm (Fin n ⊕ T → ZMod N),
        (∀ v, label (π v) = vectorAct E T gal (label v)) ∧
        ∀ y : G, fullGridEquiv _ N (torusCenterPerm π (markAddEquiv b (mixedOrder ιe N y))) ∘ ιe =
          residuePoint (a.val.mulVec y.toAdd)) ∧
      LocalModel δ loss (some accuracy) power budget cost a (globalFullTransform (fun _ : Fin k => M)
        (fun j => algebraMap K ℂ (origin j))) (orbitEmbedding τ gal).toRingHom divisionQ
        (fun _ => char₀) (fun j => algebraMap K F (origin j)) ζ left := by
  intro x φ Ψ M g f retained V hVM hM hV pol w jet p raw op left
  have hh' (j) : ‖φ (algebraMap K F (origin j))‖ ≤ (m:ℝ)^power := by
    rw [φ.commutes]
    exact hh j
  have hσ (z : F) : φ.toRingHom z = σ (algebraMap F L (gal z)) := hστ (gal z)
  obtain ⟨π,hπ,hζ₀,run⟩ := mixedGaloisWave E (exp.comp basis.toLinearMap.toAddMonoidHom)
    (restrictPoints E.total (embeddingArrow σ)) σ.toRingHom label hlab hi ho gal φ.toRingHom hσ ιe
  obtain ⟨a,ha₀⟩ := run b
  refine ⟨a,⟨π,hπ,ha₀⟩,?_⟩
  have hleft : left = fun r u => (waveShear ((p.trans (productPerm l J (markAddEquiv b).toEquiv)).trans p.symm)
      ((raw (r,u)).submatrix p p)).map (eval (fun j => (x j : F))) := by
    funext r u
    ext j k'
    simp only [left, op, waveShear, Matrix.submatrix_apply, Matrix.map_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [hleft]
  have hdir : (fun j => algebraMap K ℂ (origin j)) = fun j => φ (algebraMap K F (origin j)) :=
    funext fun j => (φ.commutes _).symm
  rw [hdir]
  refine model_of_fixed_phase δ loss (some accuracy) power budget cost τ.toRingHom φ.toRingHom
    ζ char₀ hζ hroot hc hv (fun j => algebraMap K F (origin j)) (fun _ => M) (fun _ => V)
    (fun _ => hVM) hh' (fun _ => hM) (fun _ => hV) ℓ hl hs hn ha hm
    (fun i => (x i : F)) (mixedOrder ιe N) (markAddEquiv b).toEquiv pol
    (fun y => y.1.val) (fun y => (label y.2.1).2.toMul) χ (ιe.symm (.inl ())) w order hside a ?_
  intro r u
  have src := mixedAnalyticRow J m ℓ R φ.toRingHom (fun i => (x i : F)) a Ψ (mixedOrder ιe N)
    (markAddEquiv b).toEquiv (torusCenterPerm π) ιe (pol (r,u)) (fun y => (label y.2.1).2.toMul)
    (χ (r,u)) order ((2:ℝ)^(-((m:ℝ)*δ^(2*exponent l k)*(smoothR m)^(max (loss+3) accuracy + 4))))
    ((2:ℝ)^((m:ℝ)*δ^(2*exponent l k)*(smoothR m)^cost)) V chart cut S eta H bits (f (r,u))
  simp only [map_intCast] at src
  refine src hVM ha₀ (fun _ => rfl) (hζ₀ (χ (r,u))) hchart hcut (retained (r,u)) hε hW htube ?_
  intro y hy hdist
  obtain ⟨hs₀,hp'⟩ := mixedGridCenter (E := E) e ιe exp basis σ label hlab gal φ hσ π hπ y
  exact mixedGridGood C hexp t D hD e ιe basis label y (keep y hy) φ (q (r,u)) P hP x order J
    (Q484.FourierCut.gridPoint (fullGridEquiv _ N (torusCenterPerm π y) ∘ ιe))
    hs₀ hp' heta hr hbound balls hdist
#print axioms actualPhaseAction
end
end Q484.QuantTheta

