import Q484.SignedFull.ActualPhaseCertified
import Q484.SignedFull.ActualPhaseLetters
import Q484.SignedFull.ActualPhaseOrbit
import Q484.QuantFull.ReceivingRetainedBudget
import Q484.QuantFull.AllRetainedRows
import Q484.ChartPhysical.MixedRetained
import Q484.QuantFull.AllGridRows
import Q484.ChartPhysical.MixedMass
import Q484.ChartPhysical.MixedBudget
import Q484.ChartPhysical.MixedCut
import Q484.MixedFull.MarkedDirections

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct Classical
namespace Q484.QuantTheta
open Q484.FourierCut Q484.ReceivingFull Q484.Mixed Q484.PositiveSection Q484.Smooth
open Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main
open Q484.Arch Q484.TangentBase Q484.Scales MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
variable {Idx : Type} [Fintype Idx]

open Q484.ChartPhysical Q484.OneEquation Q484.General Q484.Local Q484.Division Q484.Spread
open scoped Matrix
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)
open Q484.Crystal Q484.Signed Q484.TraceNext Q484.CompareFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.Corners Q484.Compression Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 18000000
theorem actualPhaseRetainedCertified [NumberField K]
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp)
    {n dim l : ℕ} {ρ T : Type} [Fintype ρ] [Fintype T] [DecidableEq T]
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (f : A.variety.left ⟶ space Idx K) (i : Idx) (hi : f ⁻¹ᵁ U K i ≠ ⊥)
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ]
      (Fin n → ℂ))
    (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
    (hD : ∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
      ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
        sectionValue C.U (D i s) y.toMul.left hy)

    (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U)
    {m deg : ℕ → ℕ} (scale : PaperScale m deg) {power : ℕ} (hp : 2 ≤ power)
    {B : ℝ} (hB : 0 ≤ B) (d a d₀ k e₁ : ℕ)
    (loss accuracy cost budget : ℝ) (hα : 0 ≤ exponent l power)
    (hT : 0 ≤ max (loss+3) accuracy + 4) (hcost : ((d₀+7+2+8:ℕ):ℝ) ≤ cost) :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ j in atTop,
      let R := smoothR (m j)
      let N := m j ^ power
      let rad := (R ^ ((b : ℝ) + 1))⁻¹
      let bound := (2 : ℝ)^⌈R^2⌉₊
      let prec := precision (exponent l power) (m j) (deg j)
      let s := ((d₀+7+2+6:ℕ):ℝ) + 1
      let ℓ := ⌈prec * R ^ (s + (max (loss+3) accuracy + 4) + (k : ℝ) + 70 + ((b:ℝ)+1) + 1)⌉₊
      0 < N ∧ 0 < ℓ ∧ ℓ * ⌊R⌋₊^40 ≤ N ∧ ℓ ≤ (m j)^2 ∧ ∀ [NeZero N],
      let J := jetOrder (m j)
      let Ω := ((Fin power × Fin ⌈(Q484.Scales.X (m j))^3⌉₊) × BoundedFrequency l (m j))
      let G := Multiplicative (Fin l → ZMod N)
      let Y := FullGrid (Fin n ⊕ T) N
      ∀ {F L : Type} [Field F] [Field L] [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L] [Normal K F]
    (σ : L →ₐ[K] ℂ) (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hlab : ∀ w, vectorEmbedding E T (restrictPoints E.total (embeddingArrow σ))
      σ.toRingHom (vectorTower E T F L (label w)) =
      periodValue (complexProductExp (exp.comp basis.toLinearMap.toAddMonoidHom)) N w)
    (hi : Function.Injective label) (ho : ∀ z, N • z = 0 → ∃ v, label v = z)
    (order Q power₀ : ℕ) (q : Ω → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F) (χ : Ω → T → ℤ)
    (P : Fin n → ρ → MvPolynomial ρ K)
    (hP : letI := (sectionConstants C).toAlgebra
          ∀ i j, aeval C.coord (P i j) = D i (C.coord j))
    (b : Fin n ⊕ T → ZMod N)
    [NumberField F] [IsScalarTower ℚ K F]
    {I₀ J₀ : Type} (row col : J₀ → I₀) (sc : ℕ) (idx : Fin n ⊕ T → Option (MarkIndex I₀ J₀))
    {L₀ : ℕ} (i : MarkParam I₀ J₀ → Fin L₀)
    (τ : F →ₐ[ℚ] ℂ) (gal : F ≃ₐ[K] F) (hτ : ∀ a : K, τ (algebraMap K F a) = algebraMap K ℂ a)
    (hστ : ∀ z : F, τ z = σ (algebraMap F L z))
    (ζ : F) (char₀ : G → G →* Fˣ)
    (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1)
    (hc : Function.Injective char₀)
    (hv : ∀ x y, (char₀ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (origin : (Fin power → Fin l) → K)
    (hh : ∀ i, ‖algebraMap K ℂ (origin i)‖ ≤ (m j:ℝ)^power₀)
    (chart : Finset Y),
    let x := signedSite row col sc idx i
    let Ψ := LinearMap.toMatrix' (basis.trans t).symm.toLinearMap
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix (fun i => (x i : ℂ))).submatrix ιe ιe)ᵀ
    (2:ℝ)^30 * (2*l+2:ℕ) ≤ budget →
    (3 * (ℓ * ⌊R⌋₊ ^ 40) : ℕ) ≤ prec*R^cost →
    chart.card * ⌊R⌋₊^40 ≤ Fintype.card Y →
    (∀ y ∉ chart, mixedKeep C (fun j : Option (Fin dim) => (gridBlock 0 label y (j.map e)).1)) →
          (∀ τ : F →+* ℂ, ∀ r t, simplexMass (MvPolynomial.map τ (mixedFullField e P r t)) ≤ B) →
          (∀ r t, (mixedFullField (F := F) e P r t).totalDegree ≤ d) →
          (∀ u (τ : F →+* ℂ), simplexMass (MvPolynomial.map τ (q u)) ≤ (2:ℝ)^(prec * R^d₀)) →
          (∀ u, (q u).totalDegree ≤ Q) → (order:ℝ) ≤ prec * R^d₀ → (Q:ℝ) ≤ prec * R^d₀ →
          (∀ r, |(x r:ℝ)| ≤ (m j:ℝ)^a) → J ≤ m j * ⌈R⌉₊ ^ (k+65) →
          (∀ u, ‖torusGridLinear ιe (χ u)‖ ≤ prec * R^(d₀+7)) →
          (∀ u, 1 + ‖markLinear ιe‖ * ‖∑ r, (χ u r : ℂ) * (x (.inr r) : ℂ)‖ *
            (1 + rad) ≤ bound) →
          1 ≤ (m j:ℝ)^e₁ → 2 * Real.pi ≤ (m j:ℝ)^e₁ →
          (∀ r, (∑ t, ‖symbolDirections M r t‖) * (2 * Real.pi) ≤ (m j:ℝ)^e₁) →
    ∀ (V : Matrix (Fin l) (Fin l) ℂ), V * M = 1 →
    (∀ i j₀, ‖M i j₀‖ ≤ (m j:ℝ)^power₀) → (∀ i j₀, ‖V i j₀‖ ≤ (m j:ℝ)^power₀) →
    let pol := fun (u : Ω) y (j : Fin l → ℕ) => mixedGridPolynomial e (mixedDirectionIndex e ιe)
      C D label y order (max J (∑ i, j i)) (q u) j
    let w := fun u i => (gridWeight ιe (χ u) i : F)
    let jet := fun u (y : Y) => correctedTorusJet (Fin n) y.1.val N (label y.2.1).2.toMul
      (χ u) (ιe.symm (.inl ())) (markedWeight (Fin n) (χ u) (ιe.symm (.inl ())) (w u)) order
    let p := Equiv.prodCongr (Equiv.refl (JetIndex l J)) (mixedOrder ιe N)
    let raw := fun u => productJet J (fun y => jetConvolution (pol u y) (jet u y))
    let op := fun u => waveShear (productPerm l J (markAddEquiv b).toEquiv) (raw u)
    ∀ [Nonempty (Fin ⌈(Q484.Scales.X (m j))^3⌉₊)] {count deleted : ℕ}, 1+6*(count:ℝ) ≤ R →
    ∀ (T₀ U₀ : Matrix (JetIndex l J × Y) (JetIndex l J × Y) F),
    ((1-T₀).rank:ℝ)*(R)^31 ≤ (Fintype.card (JetIndex l J × Y):ℝ)*(2*(count:ℝ)) →
    ((1-U₀).rank:ℝ)*(R)^31 ≤ (Fintype.card (JetIndex l J × Y):ℝ)*(2*(count:ℝ)) →
    (deleted:ℝ)*(R)^31 ≤ Fintype.card (JetIndex l J × Y) →
    let π := productPerm l J (markAddEquiv b).toEquiv
    ∀ (lift : Ω → Matrix (JetIndex l J × Y) (JetIndex l J × Y) F),
    (∀ u, (lift u).rank ≤ deleted + (1-U₀).rank + (1-waveShear π T₀).rank) →
    0 < power → ∀ (group : AddSubgroup ((Fin power → Fin l) → ZMod N)), group.index = m j →
    ∀ (_idx : Fin (power*(⌈(Q484.Scales.X (m j))^3⌉₊*l)) ≃ Fin power × (Fin ⌈(Q484.Scales.X (m j))^3⌉₊) × Fin l),
    let P₁ := ↥((fullSelectionIndices (Fin power) ((Fin ⌈(Q484.Scales.X (m j))^3⌉₊) × Fin l))ᶜ)
    let full := collapsedFull P₁ (Fin power → (Fin ⌈(Q484.Scales.X (m j))^3⌉₊))
    let j₀ := ⌈(m j:ℝ)*(R)^20⌉₊
    let H₀ := Fintype.card (JetIndex (fullᶜ).card j₀ × (((P₁ → ZMod N) ×
      ((Fin power × Fin ⌈(Q484.Scales.X (m j))^3⌉₊) → JetIndex l J)) × (Fin (power*(⌈(Q484.Scales.X (m j))^3⌉₊*l)) → Fin N)))
    let labels := allowedLabels (Fin ⌈(Q484.Scales.X (m j))^3⌉₊) (group : Set ((Fin power → Fin l) → ZMod N))
    let I := Subtype labels × ((RetainedBox full (m j) j₀ × ((Fin power × Fin ⌈(Q484.Scales.X (m j))^3⌉₊) → G)) × ((Fin power × Fin ⌈(Q484.Scales.X (m j))^3⌉₊) → JetIndex l J))
    let new := fun u => op u * (waveShear π T₀).map (MvPolynomial.C : F →+* MvPolynomial (Fin n ⊕ T) F) +
      (lift u).map MvPolynomial.C
    let dir := fun i => (MvPolynomial.C (algebraMap K F (origin i)) : MvPolynomial (Fin n ⊕ T) F)
    ∀ a : (Matrix (Fin l) (Fin l) (ZMod N))ˣ,
      (∃ π₀ : Equiv.Perm (Fin n ⊕ T → ZMod N),
        (∀ v, label (π₀ v) = vectorAct E T gal (label v)) ∧
        ∀ y : G, fullGridEquiv _ N (torusCenterPerm π₀ (markAddEquiv b (mixedOrder ιe N y))) ∘ ιe =
          residuePoint (a.val.mulVec y.toAdd)) →
      LocalizedLetters (deg j : ℝ) loss (some accuracy) power₀ (budget+1) cost group a
        (globalFullTransform (fun _ : Fin power => M) (fun j => algebraMap K ℂ (origin j)))
        (orbitEmbedding τ gal).toRingHom I
        (fun a => (modelReplacement labels full (m j) j₀ J (fun r u => (new (r,u)).submatrix p p)
          dir (fun _ => char₀) ζ divisionQ a).map (MvPolynomial.eval (fun a => (x a : F))))
        H₀ (l^power*full.card) N (gridS power (m j)) := by
  filter_upwards [mixedRetained hexp hs e ιe basis f i hi C hC scale hp hα hT hB d a d₀ k e₁] with b hb
  filter_upwards [hb, receivingRetainedBudget scale ιe hp k d₀ b hα hT hcost,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with j hj fees hR
  intro R N rad bound prec s ℓ
  obtain ⟨hn,he,hr,hw,hrad,hgrid⟩ := hj
  obtain ⟨hl,hf,hside₀,hm,fee⟩ := fees
  refine ⟨hn,hl,hside₀,hm,?_⟩
  intro instN J Ω G Y F L instF instL algF algL algFL tower normF σ label hlab hinj ho order Q power₀
    q χ P hP b₀ nf tower₀ I₀ J₀ row col sc idx L₀ node τ gal hτ hστ ζ char₀ hζ hroot hc hv origin hh chart
    x Ψ M ha hside hchart keep hmass hdeg hq hQ hord hQ' hx hJ hχ hmark h1 hπ hd V hVM hM hV
  obtain ⟨cut, S, hcut, htube, balls, ret⟩ := @hgrid instN
  obtain ⟨hε,hW⟩ := @fee instN J hJ
  let H := ⌈prec * R ^ ((d₀+7+2+6:ℕ):ℝ)⌉₊
  let bits := ⌈prec * R ^ (s + (max (loss+3) accuracy + 4) + (k : ℝ) + 70)⌉₊
  let φ : F →ₐ[K] ℂ := { (orbitEmbedding τ gal).toRingHom with
    commutes' := fun a => by
      change τ (gal (algebraMap K F a)) = _
      rw [gal.commutes, hτ] }
  have ret₀ := ret P q χ x φ J order Q (symbolDirections M) hmass hdeg hq hQ hord hQ' hx hJ hχ hmark h1 hπ hd
  intro pol w jet p raw op nb count deleted hcount T₀ U₀ ht hu hdel π lift hlift hk group hindex reidx
  have model := actualPhaseCertified (m := m j) (k := power) C hexp t D hD e ιe basis σ label hlab hinj ho ℓ order (deg j : ℝ) budget accuracy cost loss
    power₀ q χ P hP b₀ row col sc idx node τ gal hτ hστ ζ char₀ hζ hroot hc hv origin hh hl hR hside₀ ha hm
    hside chart cut S (8 * (R ^ b)⁻¹) H bits rad bound hchart hcut keep he hr hw balls hε hW htube
    ret₀ V hVM hM hV hcount T₀ U₀ ht hu hdel lift hlift hk group hindex reidx
  exact model
#print axioms actualPhaseRetainedCertified
end Q484.QuantTheta


