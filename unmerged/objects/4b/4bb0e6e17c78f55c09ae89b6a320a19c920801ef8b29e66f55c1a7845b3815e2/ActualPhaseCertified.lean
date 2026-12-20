import Q484.SignedFull.ActualPhaseUnique
import Q484.SignedFull.ActualPhaseAction
import Q484.SignedFull.ActualPhaseOrbit
import Q484.SignedFull.LocalPhysical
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
local notation "β₀" => Fin ⌈(Q484.Scales.X m)^3⌉₊
local notation "Regs" => (Fin k × β₀)
local notation "Block" => (JetIndex l J × Y)
include hexp hD in
theorem actualPhaseCertified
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
    ∀ [Nonempty β₀] {count deleted : ℕ}, 1+6*(count:ℝ) ≤ smoothR m →
    ∀ (T₀ U₀ : Matrix Block Block F),
    ((1-T₀).rank:ℝ)*(smoothR m)^31 ≤ (Fintype.card Block:ℝ)*(2*(count:ℝ)) →
    ((1-U₀).rank:ℝ)*(smoothR m)^31 ≤ (Fintype.card Block:ℝ)*(2*(count:ℝ)) →
    (deleted:ℝ)*(smoothR m)^31 ≤ Fintype.card Block →
    let π := productPerm l J (markAddEquiv b).toEquiv
    ∀ (lift : Ω → Matrix Block Block F),
    (∀ u, (lift u).rank ≤ deleted + (1-U₀).rank + (1-waveShear π T₀).rank) →
    0 < k → ∀ (group : AddSubgroup ((Fin k → Fin l) → ZMod N)), group.index = m →
    ∀ (_idx : Fin (k*(⌈(Q484.Scales.X m)^3⌉₊*l)) ≃ Fin k × β₀ × Fin l),
    let P₁ := ↥((fullSelectionIndices (Fin k) (β₀ × Fin l))ᶜ)
    let full := collapsedFull P₁ (Fin k → β₀)
    let j₀ := ⌈(m:ℝ)*(smoothR m)^20⌉₊
    let H₀ := Fintype.card (JetIndex (fullᶜ).card j₀ × (((P₁ → ZMod N) ×
      (Regs → JetIndex l J)) × (Fin (k*(⌈(Q484.Scales.X m)^3⌉₊*l)) → Fin N)))
    let labels := allowedLabels β₀ (group : Set ((Fin k → Fin l) → ZMod N))
    let I := Subtype labels × ((RetainedBox full m j₀ × (Regs → G)) × (Regs → JetIndex l J))
    let new := fun u => op u * (waveShear π T₀).map (MvPolynomial.C : F →+* MvPolynomial (Fin n ⊕ T) F) +
      (lift u).map MvPolynomial.C
    let dir := fun i => (MvPolynomial.C (algebraMap K F (origin i)) : MvPolynomial (Fin n ⊕ T) F)
    ∀ a : (Matrix (Fin l) (Fin l) (ZMod N))ˣ,
      (∃ π₀ : Equiv.Perm (Fin n ⊕ T → ZMod N),
        (∀ v, label (π₀ v) = vectorAct E T gal (label v)) ∧
        ∀ y : G, fullGridEquiv _ N (torusCenterPerm π₀ (markAddEquiv b (mixedOrder ιe N y))) ∘ ιe =
          residuePoint (a.val.mulVec y.toAdd)) →
      LocalizedLetters δ loss (some accuracy) power (budget+1) cost group a
        (globalFullTransform (fun _ : Fin k => M) (fun j => algebraMap K ℂ (origin j)))
        (orbitEmbedding τ gal).toRingHom I
        (fun a => (modelReplacement labels full m j₀ J (fun r u => (new (r,u)).submatrix p p)
          dir (fun _ => char₀) ζ divisionQ a).map (MvPolynomial.eval (fun a => (x a : F))))
        H₀ (l^k*full.card) N (gridS k m) := by
  intro x φ Ψ M g f retained V hVM hM hV pol w jet p raw op nb count deleted hcount T₀ U₀ ht hu hd π lift hlift hk group hindex reidx
  intro P₁ full j₀ H₀ labels I new dir a ha₀
  obtain ⟨a',ha',model⟩ := actualPhaseAction C hexp t D hD e ιe basis σ label hlab hi ho
    ℓ order δ budget accuracy cost loss power q χ P hP b row col scale idx i τ gal hτ hστ ζ char₀ hζ hroot hc hv
    origin hh hl hs hn ha hm hside chart cut S eta H bits rad bound hchart hcut keep heta hr hbound balls hε hW
    htube retained V hVM hM hV
  have huq : a = a' := by
    apply physical_action_unique ιe b label hi (vectorAct E T gal) a a'
    intro r hr
    rcases hr with hr|hr
    · rw [hr]
      exact ha₀
    · have hr' : r = a' := hr
      rw [hr']
      exact ha'
  subst a'
  exact LocalModel.localizedOfPhysical p (fun r u => op (r,u)) (fun j => (x j : F)) model
    (smoothR_pos m) hcount T₀ U₀ π ht hu hd (fun r u => lift (r,u)) (fun r u => hlift (r,u))
    hk group hindex reidx divisionQ_bijective (fun _ => hc)
#print axioms actualPhaseCertified
end
end Q484.QuantTheta

