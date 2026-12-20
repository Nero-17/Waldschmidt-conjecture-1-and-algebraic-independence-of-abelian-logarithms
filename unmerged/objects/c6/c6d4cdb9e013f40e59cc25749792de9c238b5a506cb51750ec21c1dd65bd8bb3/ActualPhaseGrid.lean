import Q484.QuantFull.AllGridRowsOfGood
import Q484.SignedFull.ActualPhase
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
theorem actualPhaseGrid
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
    (b : Fin n ⊕ T → ZMod N) (x : Fin n ⊕ T → ℤ) (φ : F →ₐ[K] ℂ)
    (ζ : F) (char₀ : G → G →* Fˣ) (σ₀ : F →+* ℂ)
    (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1)
    (hc : Function.Injective char₀)
    (hv : ∀ x y, (char₀ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (origin : (Fin k → Fin l) → F)
    (hh : ∀ i, ‖φ (origin i)‖ ≤ (m:ℝ)^power)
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
    let Ψ := LinearMap.toMatrix' (basis.trans t).symm.toLinearMap
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix (fun i => (x i : ℂ))).submatrix ιe ιe)ᵀ
    let g := mixedGridGenerators (E := E) e ιe exp basis C
    let f := fun u => conjugatePolynomial φ.toRingHom
      (nodeDiscPoly order (discParameter ((fun i => (x i : F)) ∘ e))
        (nodeDerivativePolynomial (zeroWordD (mixedFullField (F := F) e P)) (q u))) g
    (∀ u, retainedJets S eta ℓ H bits J (symbolDirections M)
      (f u * markedTorusSymbol (markLinear ιe) (torusGridLinear ιe (χ u))
        (∑ r, (χ u r : ℂ) * (x (.inr r) : ℂ)) order)) →
    (∀ (u : Ω) (y : Y), mixedKeep C (fun j : Option (Fin dim) => (gridBlock 0 label y (j.map e)).1) →
      ∀ c : Fin l → ℝ,
      (c ((mixedDirectionIndex e ιe).symm (.inl ())) : ℂ) = (y.1.val : ℂ) / ((m^k : ℕ) : ℂ) →
      (∀ j : Option (Fin dim), exp (basis ((fun r => (c r : ℂ)) ∘ mixedBlock e (mixedDirectionIndex e ιe) j)) =
        restrictPoints E.total (embeddingArrow φ) (gridBlock 0 label y (j.map e)).1) →
      3 * eta ≤ Metric.infDist c Sᶜ →
      AnalyticAt ℂ (f u) (fun i => (c i : ℂ)) ∧
      ∀ᶠ ξ in 𝓝 (0 : Fin l → ℂ), HasSum (fun j => φ (eval (fun i => (x i : F))
        (mixedGridPolynomial e (mixedDirectionIndex e ιe) C D label y order
          (max J (∑ i, j i)) (q u) j)) * ∏ i, ξ i ^ j i)
          (f u ((fun i => (c i : ℂ)) + ∑ i, ξ i • symbolDirections M i))) →
    ∀ (V : Matrix (Fin l) (Fin l) ℂ), V * M = 1 →
    (∀ i j, ‖M i j‖ ≤ (m:ℝ)^power) → (∀ i j, ‖V i j‖ ≤ (m:ℝ)^power) →
    let pol := fun (u : Ω) y (j : Fin l → ℕ) => mixedGridPolynomial e (mixedDirectionIndex e ιe)
      C D label y order (max J (∑ i, j i)) (q u) j
    let w := fun u i => (gridWeight ιe (χ u) i : F)
    let jet := fun u (y : Y) => correctedTorusJet (Fin n) y.1.val N (label y.2.1).2.toMul
      (χ u) (ιe.symm (.inl ())) (markedWeight (Fin n) (χ u) (ιe.symm (.inl ())) (w u)) order
    let p := Equiv.prodCongr (Equiv.refl (JetIndex l J)) (mixedOrder ιe N)
    let raw := fun u => productJet J (fun y => jetConvolution (pol u y) (jet u y))
    let perm := (p.trans (productPerm l J (markAddEquiv b).toEquiv)).trans p.symm
    let left := fun r u => (waveShear perm ((raw (r,u)).submatrix p p)).map (eval (fun i => (x i : F)))
    ∃ a : (Matrix (Fin l) (Fin l) (ZMod N))ˣ,
      LocalModel δ loss (some accuracy) power budget cost a (globalFullTransform (fun _ : Fin k => M)
        (fun i => φ (origin i))) φ.toRingHom divisionQ (fun _ => char₀) origin ζ left := by
  intro Ψ M g f retained good V hVM hM hV pol w jet p raw perm left
  have rows := allGridRowsOfGood C hexp t D hD e ιe basis σ label hlab hi ho J m ℓ R order _ _ q χ P hP b x φ
    chart cut S eta H bits rad bound hchart hcut keep heta hr hbound balls hε hW htube retained good
  refine model_of_actual_phase δ loss (some accuracy) power budget cost σ₀ φ.toRingHom ζ char₀ hζ hroot hc hv origin
    (fun _ => M) (fun _ => V) (fun _ => hVM) hh (fun _ => hM) (fun _ => hV)
    ℓ hl hs hn ha hm (fun i => (x i : F)) (mixedOrder ιe N) (markAddEquiv b).toEquiv pol
    (fun y => y.1.val) (fun y => (label y.2.1).2.toMul) χ (ιe.symm (.inl ())) w order hside ?_
  obtain ⟨a,all⟩ := rows
  exact ⟨a, fun r u => all (r,u)⟩

#print axioms actualPhaseGrid
end
end Q484.QuantTheta

