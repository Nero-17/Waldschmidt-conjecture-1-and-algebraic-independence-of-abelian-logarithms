import Q484.QuantFull.EventualSourceControls
import Q484.QuantFull.EventualTowerOrbit
import Q484.QuantFull.PureTowerRawOrbit
import Q484.QuantFull.PureSourceNorm
import Q484.QuantFull.SourceRetainedBudget
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology Classical
namespace Q484.QuantTheta
open Q484.ChartPhysical Q484.General Q484.Scales Q484.CompareFull Q484.Projection.ProjectiveChart 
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
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency true
local notation "Σ₀" => Unit ⊕ (Option (Fin dim) × ρ)


open Q484.Mixed Q484.Division Q484.Spread Q484.Main Q484.Smooth
open scoped Matrix
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)
variable {F Ω : Type} [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L]
     [Fintype T] [DecidableEq T] {N : ℕ} [NeZero N]
local notation "Y" => FullGrid (Fin n ⊕ T) N
local notation "G" => Multiplicative (Fin l → ZMod N)

def sourceOrbitAt [NumberField K] [Algebra L ℂ] [IsScalarTower K L ℂ]
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (U₀ : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) (w : T → ℂ)
    (m N ℓ d k : ℕ) (R P T' C₀ : ℝ) : Prop :=
      let z₀ := Sum.elim (t U₀) w
      let Ψ := LinearMap.toMatrix' (basis.trans t).symm.toLinearMap
      let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix z₀).submatrix ιe ιe)ᵀ

      ∀ [NeZero N] {F : Type} [Field F] [NumberField F] [Algebra K F] [Algebra F L]
        [IsScalarTower K F L],
      ∀ (σ₀ : F →ₐ[ℚ] ℂ) (hσ₀ : ∀ x, σ₀ x = algebraMap L ℂ (algebraMap F L x)) (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hlab : ∀ w, vectorEmbedding E T (towerPoints K L ℂ E.total)
      (algebraMap L ℂ) (vectorTower E T F L (label w)) =
      periodValue (complexProductExp (exp.comp basis.toLinearMap.toAddMonoidHom)) N w)
    (Q : vectorPoints E T F)
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
    (hf : ∀ g : F ≃ₐ[K] F, vectorAct E T g (N • Q) = N • Q)
    
    (hdiv : vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
      (vectorTower E T F L Q) = complexProductExp (exp.comp basis.toLinearMap.toAddMonoidHom)
        ((N : ℂ)⁻¹ • Sum.elim (basis.symm U₀) (complexTorusFrame.symm w)))
    (chart : Finset (FullGrid (Fin n ⊕ T) N))
    (hchart : chart.card * ⌊R⌋₊^40 ≤ Fintype.card (FullGrid (Fin n ⊕ T) N))
    (keep : ∀ y ∉ chart, mixedKeep C (fun j : Option (Fin dim) => (gridBlock Q label y (j.map e)).1))
    (q : BoundedFrequency l m → MvPolynomial Σ₀ F)
    (J : ℕ) (hJ : J ≤ m * ⌈R⌉₊^(k+65))
    (hdeg : ∀ u, ((q u).totalDegree:ℝ) ≤ (m:ℝ)*R^(d+3))
    (hlog : ∀ u (τ : F →+* ℂ), Real.log (1 + ∑ a ∈ (q u).support, ‖τ ((q u).coeff a)‖) ≤ (m:ℝ)*R^(d+3))
    (g : F ≃ₐ[K] F) (freq : BoundedFrequency l m),
    letI := vectorAction E T F
    let b₁ := fun y : FullGrid (Fin n ⊕ T) N => letterCoeff (q freq)
      (mixedCoordinates e (mixedDirectionIndex e ιe) C D ((y.1.val : F) / N)
        (fun j => (gridBlock Q label y (j.map e)).1))
    let extra := fun y => torusJet (pureColumnValue e label y) (pureColumnFreq e ιe freq)
      (fun i => (pureColumnWeight e ιe freq i : F))
    let u := fun y => torusJet (gridTorus label Q y) (sourceTorusFreq ιe freq) (fun i => (gridWeight ιe (sourceTorusFreq ιe freq) i : F))
    RawOrbit ιe label hi ho Q hf J m ℓ ⌊R⌋₊ g (Q484.Quant.orbitEmbedding σ₀ g).toRingHom M
      (fun y => Q484.Mixed.jetConvolution (Q484.Mixed.jetConvolution (b₁ y) (extra y)) (u y))
      ((2:ℝ)^(-(P*R^T'))) ((2:ℝ)^(P*R^C₀))

include hexp hD in
theorem eventualSourceOrbit [NumberField K] [Algebra L ℂ] [IsScalarTower K L ℂ]
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (U₀ : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) (w : T → ℂ)
    (hs : Function.Surjective exp)
    {Idx : Type} [Fintype Idx] (f : A.variety.left ⟶ space Idx K)
    (i : Idx) (hi₀ : f ⁻¹ᵁ U K i ≠ ⊥)
    (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U)
    {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) {power : ℕ} (hp : 2 ≤ power)
    {α T' C₀ : ℝ} (hα : 0 ≤ α) (hT : 0 ≤ T') (d k : ℕ)
    (hC₀ : ((d+6+2+8:ℕ):ℝ) ≤ C₀) :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ j in atTop,
      let m := seq j
      let N := m^power
      let R := smoothR m
      let P := precision α m (deg j)
      let s := ((d+6+2+6:ℕ):ℝ) + 1
      let ℓ := ⌈P * R ^ (s + T' + (k:ℝ) + 70 + ((b:ℝ)+1) + 1)⌉₊
      0 < ℓ ∧ 0 < ⌊R⌋₊ ∧ ℓ * ⌊R⌋₊ ^ 40 ≤ N ∧ ℓ ≤ m^2 ∧
      sourceOrbitAt (L := L) C t D e exp ιe basis U₀ w m N ℓ d k R P T' C₀ := by
  let z := Sum.elim (t U₀) w
  let Ψ₀ := LinearMap.toMatrix' (basis.trans t).symm.toLinearMap
  let M₀ := ((periodDiagonal ω (ω • period Ψ₀ ω⁻¹) * jetMatrix z).submatrix ιe ιe)ᵀ
  refine (eventualTowerOrbit (L := L) C hexp t D hD e ιe basis U₀ w hs f i hi₀ hC
    scale hp hα hT (d+6) k 1 hC₀).mono ?_
  intro b hb
  refine (hb.and (eventualSourceControls e ιe z M₀ scale hα d)).mono ?_
  rintro j ⟨hj,hc⟩
  intro m N R P s ℓ
  obtain ⟨hl,hR,hN,hlm,orb⟩ := hj
  obtain ⟨hm,hpi,hdir,hnorm,hdegQ,poly⟩ := hc
  refine ⟨hl,hR,hN,hlm,?_⟩
  unfold sourceOrbitAt
  intro z₀ Ψ M nz F fld nf alg algl st σ₀ hσ₀ label hlab Q hi ho hf hdiv chart hchart keep q J hJ
    hdeg hlog g freq
  unfold towerOrbitAt at orb
  exact @orb nz F fld nf alg algl st σ₀ hσ₀ label hlab Q hi ho hf hdiv chart hchart keep q
    (sourceTorusFreq ιe) J ⌊(m:ℝ)*R^(d+3)⌋₊ hJ
    (fun u => (poly (q u) (hdeg u) (hlog u)).2)
    (fun u => (poly (q u) (hdeg u) (hlog u)).1)
    hdegQ hnorm hm hpi hdir g freq

#print axioms eventualSourceOrbit
end
end Q484.QuantTheta



