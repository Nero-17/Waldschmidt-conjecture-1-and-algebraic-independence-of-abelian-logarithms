import Q484.SignedFull.DirectUniformRetainedPhysicalAllAccuracy
import Q484.SignedFull.SplitActualPhaseRetainedLetters
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct Classical
namespace Q484.QuantTheta.Split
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
open Q484.ExtensionsFull NumberField IsDedekindDomain
open Q484.Signed.Direct Asymptotics Q484.Height
theorem uniformPhasePhysicalAllAccuracy [NumberField K]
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
    (budget : ℝ) (hbudget : (2:ℝ)^30 * (2*l+2:ℕ) ≤ budget)
    (hα : 0 < exponent l power) (hl : 0 < l) (power₀ : ℕ)
    {heightLoss : ℕ → ℝ} (hloss : ∀ᶠ i in atTop, 1 ≤ heightLoss i)
    (hlog : (fun i => Real.log (heightLoss i)) =o[atTop] (fun i => Real.log (deg i:ℝ)))
    (I₀ J₀ : Type) [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀] [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)] (r : ℕ) :
    ∃ cost z loss : ℝ, ∀ accuracy : ℝ, ∀ᶠ b : ℕ in atTop, ∃ side : ℝ, ∀ᶠ j in atTop,
    (∀ {F Base S Y W : Type} [Field F] [NumberField F]
    [Field Base] [NumberField Base] [Algebra Base F] [IsScalarTower ℚ Base F]
    [Algebra Base ℂ] [FiniteDimensional Base F] [IsGalois Base F]
    [Fintype Y] [DecidableEq Y]
    (row col : J₀ → I₀)
    (marks : MarkIndex I₀ J₀ → ℤ)
    {length s : ℕ} (H₀ N : ℕ) (radius : ℝ) (digits : Fin (length*s) × Bool → ℤ → List S)
    (K : W → Type) [∀ v, NormedField (K v)] (σ : ∀ v, F →+* K v)
    (x : ∀ v, MarkParam I₀ J₀ → K v)
    (op : W → S → Matrix Y Y (MvPolynomial (MarkParam I₀ J₀) F)) (raw : S → Matrix Y Y F)
    (M P : ℝ)
    (sample : Q484.Signed.Direct.TrimmedSample (Base := Base) row col r marks H₀ N radius digits K σ x op raw 1
      (fun _ => waveShear (Equiv.refl Y) (1 : Matrix Y Y F)) (fun _ _ => 0) 0 1 1 M P),
    ∀ (τ : F →ₐ[ℚ] ℂ) (hτ : ∀ a : Base, τ (algebraMap Base F a) = algebraMap Base ℂ a),
    ∀ (site : W),
    let letters := op site
    let σ := σ site
    let Dp₀ := (2:ℝ)^M
    ∀ (φ : F →ₐ[Base] ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (n : ℂ) (hn : n ≠ 0)
    (hU : U.det ≠ 0)
    {L : ℕ} (i : MarkParam I₀ J₀ → Fin L) (y : MarkPower I₀ J₀ r),
    let siteLetters := fun z => (letters z).map (eval (fun j => gridNode F (i j)))
    let ρ := smoothR (m j)
    let P₀ := ((m j):ℝ)*((deg j:ℝ))^(2*exponent l power)
    ∀ [Nonempty (Fin ⌈(Q484.Scales.X (m j))^3⌉₊)] [NeZero ((m j)^power)]
    (S₀ : AddSubgroup ((Fin power → Fin l) → ZMod ((m j)^power)))
    {b₀ steps : ℕ}
    (model : S → Matrix Y Y F) (hletters : siteLetters = model)
    (hmodels : ∀ g : F ≃ₐ[Base] F,
      ∃ (g₀ : (Matrix (Fin l) (Fin l) (ZMod ((m j)^power)))ˣ)
        (direction : (Fin power → Fin l) → ℂ),
        Four (relabelGroup g₀ S₀) (deg j:ℝ) (heightLoss j) (m j) direction ∧
        Q484.CompareFull.Split.LocalizedLetters (deg j:ℝ) loss (some accuracy) power₀ (budget+1) side cost S₀ g₀ direction
          (orbitEmbedding τ g).toRingHom Y model H₀ b₀ N steps)
    (scalar : F)
    (out : Word I₀ J₀ r → Matrix (sliceEndpoint H₀ length N s) Y F)
    (input : Matrix Y (sliceEndpoint H₀ length N s) F)
    (w : Fin (length*s) × Bool → ℕ → F) (c : Fin (length*s) × Bool → Matrix Y Y F)
    (u : Fin (length*s) × Bool → ℕ → ℤ)
    (hu : ∀ t j, j ∈ waveIndices radius → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊radius^3/2⌋₊)

    {p : ℕ} {Bp Rp : ℝ} (hBp : 0 ≤ Bp)
    (hwp : ∀ t j, j ∈ waveIndices radius → ‖σ (w t j)‖ ≤ Bp)
    (hcp : ∀ t i j, ‖σ (c t i j)‖ ≤ Bp * Dp₀^(p+1))
    (hlp : ∀ t z, (digits t z).length ≤ p)
    (hBD : 1 ≤ Bp*Dp₀^(p+1)) (hα : ‖σ scalar‖ ≤ Rp)
    (ho : ∀ i j, ‖σ (directionEndpoint r out i j)‖ ≤ Bp*Dp₀^(p+1))
    (hi : ∀ i j, ‖σ (input i j)‖ ≤ Bp*Dp₀^(p+1)),
    let base := entryBasis (Ξ := S) (X := Y) (F := F)
    let matrix : S → Matrix Y Y (MvPolynomial (MarkParam I₀ J₀) F) := letters
    let raw := fun q (j : Y × Y) => matrix q j.1 j.2
    let pairs : Finset (Y × Y) := Finset.univ
    let coef := raw
    let node := fun j => gridNode F (i j)
    let op := sampledOps (weightedLetters base coef pairs) digits u
    let poly := fun t => (∑ j ∈ waveIndices radius, (MvPolynomial.C (w t j) : MvPolynomial (MarkParam I₀ J₀) F) • op t j) + (c t).map MvPolynomial.C
    let P := fun l k b => (MvPolynomial.C scalar : MvPolynomial (MarkParam I₀ J₀) F) * Q484.Tensor.sliceMatrix poly word ((out b).map MvPolynomial.C) (input.map MvPolynomial.C) l k
    let B := (2:ℝ)^(P₀*ρ^loss)
    ∀ (rank : ℕ) (δ₀ : ℝ)
    (len : ℕ) (hl : ∀ t z, (digits t z).length ≤ len)
    (hrank : (rank:ℝ) ≤ δ₀*Fintype.card Y) (hradius : radius = gridY (m j))
    (hlen : 1 ≤ len)
    (hc : ∀ t, ((c t).map (φ.restrictScalars ℚ)).rank ≤ rank)
    (hl₀ : (len:ℝ) ≤ ρ) (hp₀ : ((length*s:ℕ):ℝ) ≤ ρ)
    (hw : ∀ t j, j ∈ waveIndices radius → ‖φ.restrictScalars ℚ (w t j)‖ ≤ B)
    (hcoef : ∀ q l, l ∈ pairs → ‖φ.restrictScalars ℚ (eval node (coef q l))‖ ≤ B)
    (hc₀ : ∀ t i j, ‖φ.restrictScalars ℚ (c t i j)‖ ≤ B)
    (hf' : ∀ j l, ∑ k, nodeMass (Algebra.ofId ℚ ℂ) L ((shearPoly row col).adjugate j k) *
      ‖(samplePeriodMatrix I₀ J₀ U)⁻¹ k l‖ ≤ B)
    (hy : ‖y‖ ≤ B) (hs : ‖φ.restrictScalars ℚ scalar‖ ≤ B)
    (hout : ∀ b l j, ‖φ.restrictScalars ℚ (out b l j)‖ ≤ B)
    (hin : ∀ i j, ‖φ.restrictScalars ℚ (input i j)‖ ≤ B)
    ,
    ∃ ca ci : ℕ, physicalTileShape (m j) (deg j:ℝ) l power ca ci ∧
    RegisterModel (Fin H₀) (Fin ci) H₀ length N s ca ((m j)^11)
      ⌊(Fintype.card Y:ℝ)/stationWeight ρ δ₀⌋₊ ((2:ℝ)^(((m j):ℝ)^12))
      ((2:ℝ)^(((m j):ℝ)^12)) ((2:ℝ)^(-(P₀*ρ^accuracy)))
      (Matrix.of fun l k => correctedSite row col r marks (φ.restrictScalars ℚ) U n hn (canonicalFrame U hU) hU i
        (P l k) y)) ∧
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
    (order Q : ℕ) (q : Ω → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F) (χ : Ω → T → ℤ)
    (P : Fin n → ρ → MvPolynomial ρ K)
    (hP : letI := (sectionConstants C).toAlgebra
          ∀ i j, aeval C.coord (P i j) = D i (C.coord j))
    (b : Fin n ⊕ T → ZMod N)
    [NumberField F] [IsScalarTower ℚ K F]
    (row col : J₀ → I₀) (sc : ℕ) (idx : Fin n ⊕ T → Option (MarkIndex I₀ J₀))
    {L₀ : ℕ} (i : MarkParam I₀ J₀ → Fin L₀)
    (τ : F →ₐ[ℚ] ℂ) (gal : F ≃ₐ[K] F) (hτ : ∀ a : K, τ (algebraMap K F a) = algebraMap K ℂ a)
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
    chart.card * ⌊R⌋₊^40 ≤ Fintype.card Y →
    (∀ y ∉ chart, mixedKeep C (fun j : Option (Fin dim) => (gridBlock 0 label y (j.map e)).1)) →
          (∀ τ : F →+* ℂ, ∀ r t, simplexMass (MvPolynomial.map τ (mixedFullField e P r t)) ≤ B) →
          (∀ r t, (mixedFullField (F := F) e P r t).totalDegree ≤ d) →
          (∀ u (τ : F →+* ℂ), simplexMass (MvPolynomial.map τ (q u)) ≤ (2:ℝ)^(prec * R^d₀)) →
          (∀ u, (q u).totalDegree ≤ Q) → (order:ℝ) ≤ prec * R^d₀ → (Q:ℝ) ≤ prec * R^d₀ →
          (∀ r, |(x r:ℝ)| ≤ (m j:ℝ)^a) → J ≤ m j * ⌈R⌉₊ ^ (k+65) →
          (∀ u, ‖torusGridLinear ιe (χ u)‖ ≤ prec * R^(d₀+7)) →
          (∀ u, 1 + ‖Q484.Mixed.markLinear ιe‖ * ‖∑ r, (χ u r : ℂ) * (x (.inr r) : ℂ)‖ *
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
    ∃ a : (Matrix (Fin l) (Fin l) (ZMod N))ˣ,
      Q484.CompareFull.Split.LocalizedLetters (deg j : ℝ) loss (some accuracy) power₀ (budget+1) side cost group a
        (globalFullTransform (fun _ : Fin power => M) (fun j => algebraMap K ℂ (origin j)))
        (orbitEmbedding τ gal).toRingHom I
        (fun a => (modelReplacement labels full (m j) j₀ J (fun r u => (new (r,u)).submatrix p p)
          dir (fun _ => char₀) ζ divisionQ a).map (MvPolynomial.eval (fun a => (x a : F))))
        H₀ (l^power*full.card) N (gridS power (m j)) := by
  obtain ⟨cost,z,loss,hcost,regs⟩ := uniformRetainedPhysicalAllAccuracy (deg := fun j => (deg j:ℝ))
    scale.m_top (tendsto_natCast_atTop_atTop.comp scale.D_top) scale.log_R scale.log_D hp hl
    hα budget power₀ hloss hlog d₀ k I₀ J₀ r
  refine ⟨cost,z,loss,?_⟩
  intro accuracy
  obtain ⟨hT,reg⟩ := regs accuracy
  filter_upwards [actualPhaseRetainedLetters hexp hs e ιe basis f i hi C t D hD hC scale hp
    hB d a d₀ k e₁ loss accuracy cost budget hα.le hT hcost] with b letters
  obtain ⟨side,fit,run⟩ := reg b
  refine ⟨side,?_⟩
  filter_upwards [run,letters side,scale.m_top.eventually (eventually_ge_atTop 1),
    scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 8)] with j hj model hm hd hr
  refine ⟨hj,?_⟩
  intro R N rad bound prec s ℓ
  have hprec : 1 ≤ prec := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hm)
    (Real.one_le_rpow (Nat.one_le_cast.mpr hd) (by positivity))
  obtain ⟨hn,he,hgrid,hsize,hmodel⟩ := model
  refine ⟨hn,he,hgrid,hsize,?_⟩
  intro instN J Ω G Y F L instF instL algF algL algFL tower normF σ label hlab hinj ho order Q
    q χ P hP b₀ nf tower₀ row col sc idx L₀ node τ gal hτ ζ char₀ hζ hroot hc hv origin hh chart
  exact @hmodel instN F L instF instL algF algL algFL tower normF σ label hlab hinj ho order Q
    power₀ q χ P hP b₀ nf tower₀ I₀ J₀ row col sc idx L₀ node τ gal hτ ζ char₀ hζ hroot hc hv
    origin hh chart hbudget (fit prec R hprec hr)
#print axioms uniformPhasePhysicalAllAccuracy
end Q484.QuantTheta.Split
