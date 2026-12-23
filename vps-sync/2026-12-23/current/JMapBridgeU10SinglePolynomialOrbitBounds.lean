import Q484.QuantFull.UniformRowsAt
import Q484.QuantFull.DyadicTowerHeight
import Q484.Local.EnvelopeIdeal
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.ChartPhysical Q484.Division Q484.Local
open Q484.ChartFull
open Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true

open Q484.ReceivingFull Q484.Main Q484.Mixed
open Q484.CompareFull Q484.QuantTheta
open Q484.Tubes Q484.FourierCut
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)

open NumberField
open scoped NumberField
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

-- U10 / U10FixedRowOrbitPolynomial: specialize hr to the actual uniform layer.
-- Use this same poly in the orbit estimate before changing labels or selecting
-- representatives. The later he, hsample and LocalModel obligations remain.
theorem u10SinglePolynomialOrbitBounds {K L : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field L]
    [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n dim l : ℕ} {T ρ : Type} [Fintype T] [DecidableEq T] [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) (u : T → ℂ)
    (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
    (target : ℝ) (k power d : ℕ) (α : {x : ℝ // 0 ≤ x}) (b m aux : ℕ)
    (hr : uniformRowsAt (L := L) E C e exp t bix ιe mark u D target k power d α b m aux) :
    let σ := Unit ⊕ (Option (Fin dim) × ρ)
    let v := Sum.elim (t mark) u
    let Ψ := LinearMap.toMatrix' (e.trans t).symm.toLinearMap
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix v).submatrix ιe ιe)ᵀ
    let R := smoothR m
    let N := m ^ power
    let P := precision α.val m aux
    let cMin := towerCutExponent k d b + 41
    let ℓ := ⌈P * R ^ (towerCutExponent k d b)⌉₊
    1 ≤ R ∧ 0 < ℓ ∧ 0 < ⌊R⌋₊ ∧ ℓ * ⌊R⌋₊ ^ 40 ≤ N ∧ ℓ ≤ (m)^2 ∧
    (∀ C₀ : ℝ, cMin ≤ C₀ → ((3 * (ℓ * ⌊R⌋₊^40) : ℕ) : ℝ) ≤ P*R^C₀) ∧
    0 < N ∧ ∀ [NeZero N],
    ∃ (bits : ℕ) (bad : Finset (FullGrid (Fin n ⊕ T) N)),
      (bits:ℝ) ≤ (m:ℝ)*R^(d+3) ∧
      bad.card * ⌊R⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n ⊕ T) N) ∧
    ∀ {F : Type}
      [Field F] [NumberField F] [Algebra K F] [Algebra F L] [IsScalarTower K F L]
      (σ₀ : F →ₐ[ℚ] ℂ) (hσ₀ : ∀ x, σ₀ x = algebraMap L ℂ (algebraMap F L x))
      (im : F) (him : σ₀ im = Complex.I)
      (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
      (hlab : ∀ a, vectorEmbedding E T (towerPoints K L ℂ E.total)
        (algebraMap L ℂ) (vectorTower E T F L (label a)) =
        periodValue (complexProductExp (exp.comp e.toLinearMap.toAddMonoidHom)) N a)
      (Q : vectorPoints E T F)
      (hinj : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ a, label a = y)
      (hf : ∀ g : F ≃ₐ[K] F, vectorAct E T g (N • Q) = N • Q)
      (hdiv : vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
        (vectorTower E T F L Q) = complexProductExp (exp.comp e.toLinearMap.toAddMonoidHom)
          ((N : ℂ)⁻¹ • Sum.elim (e.symm mark) (complexTorusFrame.symm u))),
    (∀ y ∉ bad, mixedKeep C (fun a : Option (Fin dim) => (gridBlock Q label y (a.map bix)).1)) ∧
    ∃ poly : BoundedFrequency l (m) → MvPolynomial σ F,
      let H := (m:ℝ)*R^(d+3)
      (∀ f, (poly f).totalDegree ≤ ⌊H⌋₊) ∧
      jointEnvelope (K := F) (fun z => ∃ f a, (poly f).coeff a = z) (2*H) ∧
      (∀ (τ : F →+* ℂ) f a, ‖τ ((poly f).coeff a)‖ ≤ Real.exp (2*H)) ∧
      (∀ (v : FinitePlace F) f a, v ((poly f).coeff a) ≤ (v ((2:F)^bits))⁻¹) ∧
      (∃ den : Ideal (𝓞 F), den ≠ ⊥ ∧ normalizedLogNorm den ≤ 2*H ∧
        (∀ f a, IdealClears den ((poly f).coeff a)) ∧
        ∀ (τ : F →+* ℂ) f a, normalizedLogNorm den +
          Real.log (max 1 ‖τ ((poly f).coeff a)‖) ≤ 4*H) ∧
      ∀ freq,
      ((poly freq).totalDegree:ℝ) ≤ (m:ℝ)*R^(d+3) ∧
      (∀ a, ∃ l t : ℤ, (2 : F) ^ bits * (poly freq).coeff a = (l : F) + (t : F) * im) ∧
      (∀ τ : F →+* ℂ, Real.log (1 + ∑ a ∈ (poly freq).support, ‖τ ((poly freq).coeff a)‖) ≤ (m:ℝ)*R^(d+3)) ∧
      
      let b₁ := fun y : FullGrid (Fin n ⊕ T) N => letterCoeff (poly freq) (mixedCoordinates bix (mixedDirectionIndex bix ιe)
        C D ((y.1.val : F) / N) (fun a => (gridBlock Q label y (a.map bix)).1))
      let extra := fun y => torusJet (pureColumnValue bix label y) (pureColumnFreq bix ιe freq)
        (fun i => (pureColumnWeight bix ιe freq i : F))
      let tor := fun y => torusJet (gridTorus label Q y) (sourceTorusFreq ιe freq)
        (fun i => (gridWeight ιe (sourceTorusFreq ιe freq) i : F))
      let rows := fun y => Q484.Mixed.jetConvolution (Q484.Mixed.jetConvolution (b₁ y) (extra y)) (tor y)
      (∀ y ∉ bad, ∀ k : Fin l → ℕ, (∑ i, k i) < jetOrder (m) →
        ‖σ₀ (rows y k) -
          mixedMode ιe M freq y k‖ ≤ (2:ℝ)^(-((m:ℝ)*R^target))) ∧
      letI := vectorAction E T F
      ∀ C₀ : ℝ, cMin ≤ C₀ → ∀ g : F ≃ₐ[K] F, RawOrbit ιe label hinj ho Q hf (jetOrder (m)) (m) ℓ ⌊R⌋₊ g
        (Q484.Quant.orbitEmbedding σ₀ g).toRingHom M rows ((2:ℝ)^(-(P*R^(2:ℝ)))) ((2:ℝ)^(P*R^C₀)) := by
  intro σ v Ψ M R N P cMin ℓ
  obtain ⟨hR,hℓ,hfloor,hN,hm,hside,hpos,hdata⟩ := hr
  refine ⟨hR,hℓ,hfloor,hN,hm,hside,hpos,?_⟩
  intro instN
  obtain ⟨bits,bad,hbits,hbad,chooseRows⟩ := @hdata instN
  refine ⟨bits,bad,hbits,hbad,?_⟩
  intro F fld nf ak af tower σ₀ hσ₀ im him label hlab Q hinj ho hf hdiv
  obtain ⟨keep,poly,rows⟩ := chooseRows σ₀ hσ₀ im him label hlab Q hinj ho hf hdiv
  refine ⟨keep,poly,?_⟩
  intro H
  have hb : (bits : ℝ) ≤ H := hbits
  have hH := (Nat.cast_nonneg bits).trans hb
  obtain ⟨degree,env,arch,fin⟩ := dyadicTowerHeight poly bits im (dyadicTowerI σ₀ him)
    hb (fun f => (rows f).1) (fun f => (rows f).2.1) (fun f => (rows f).2.2.1)
  refine ⟨degree,env,arch,fin,?_,rows⟩
  obtain ⟨den,ne,cost,clears⟩ := env.ideal
  refine ⟨den,ne,cost,fun f a => clears _ ⟨f,a,rfl⟩,?_⟩
  intro τ f a
  have bound : Real.log (max 1 ‖τ ((poly f).coeff a)‖) ≤ 2*H := by
    apply (Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mpr
    exact max_le (Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) hH)) (arch τ f a)
  exact (add_le_add cost bound).trans_eq (by ring)

#print axioms u10SinglePolynomialOrbitBounds
end Q484.QuantTheta
