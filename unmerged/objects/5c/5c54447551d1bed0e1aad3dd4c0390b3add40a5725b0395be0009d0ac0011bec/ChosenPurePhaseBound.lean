import Q484.HeightFull.ChosenPurePhaseRetained
import Q484.ReceiveOrbit.PureReceiveNodes
import Q484.ReceiveOrbit.PureAllRetainedRows
import Q484.SignedFull.SplitActualPhaseOrbit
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
theorem chosenPurePhaseBound [NumberField K]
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
    {B : ℝ} (hB : 0 ≤ B) (d a d₀ k : ℕ)
    (loss accuracy cost budget : ℝ) (hα : 0 ≤ exponent l power)
    (hT : 0 ≤ max (loss+3) accuracy + 4) (hcost : ((d₀+7+2+8:ℕ):ℝ) ≤ cost) :
    ∀ᶠ b : ℕ in atTop, ∀ side : ℝ, ∀ᶠ j in atTop,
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
    (order Q power₀ : ℕ) (q : Ω → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F) 
    (P : Fin n → ρ → MvPolynomial ρ K)
    (hP : letI := (sectionConstants C).toAlgebra
          ∀ i j, aeval C.coord (P i j) = D i (C.coord j))
    (b : Fin n ⊕ T → ZMod N)
    [NumberField F] [IsScalarTower ℚ K F]
    {I₀ J₀ : Type} (row col : J₀ → I₀) (sc : ℕ) (idx : Fin n ⊕ T → Option (MarkIndex I₀ J₀))
    {L₀ : ℕ} (i : MarkParam I₀ J₀ → Fin L₀)
    (τ : F →ₐ[ℚ] ℂ) (gal : F ≃ₐ[K] F) (hτ : ∀ a : K, τ (algebraMap K F a) = algebraMap K ℂ a)
    (ζ : F) (char₀ : G → G →* Fˣ)
    (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1)
    (hc : Function.Injective char₀)
    (hv : ∀ x y, (char₀ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (origin : (Fin power → Fin l) → K)
    (hh : ∀ i, ‖algebraMap K ℂ (origin i)‖ ≤ (m j:ℝ)^power₀)
    (chart : Finset Y),
    let freq := fun u : Ω => u.2
    let χ := fun u => sourceTorusFreq ιe (freq u)
    let x := signedSite row col sc idx i
    let Ψ := LinearMap.toMatrix' (basis.trans t).symm.toLinearMap
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix (fun i => (x i : ℂ))).submatrix ιe ιe)ᵀ
    (2:ℝ)^30 * (2*l+2:ℕ) ≤ budget →
    (3 * (ℓ * ⌊R⌋₊ ^ 40) : ℕ) ≤ prec*R^side →
    chart.card * ⌊R⌋₊^40 ≤ Fintype.card Y →
    (∀ y ∉ chart, mixedKeep C (fun j : Option (Fin dim) => (gridBlock 0 label y (j.map e)).1)) →
          (∀ τ : F →+* ℂ, ∀ r t, simplexMass (MvPolynomial.map τ (mixedFullField e P r t)) ≤ B) →
          (∀ r t, (mixedFullField (F := F) e P r t).totalDegree ≤ d) →
          (∀ u (τ : F →+* ℂ), simplexMass (MvPolynomial.map τ (q u)) ≤ (2:ℝ)^(prec * R^d₀)) →
          (∀ u, (q u).totalDegree ≤ Q) → (order:ℝ) ≤ prec * R^d₀ → (Q:ℝ) ≤ prec * R^d₀ →
    sc * (L₀ + L₀*L₀ + L₀*L₀) ≤ (m j)^a →
    ∀ (V : Matrix (Fin l) (Fin l) ℂ), V * M = 1 →
    (∀ i j₀, ‖M i j₀‖ ≤ (m j:ℝ)^power₀) → (∀ i j₀, ‖V i j₀‖ ≤ (m j:ℝ)^power₀) →
    let pol₀ := fun (u : Ω) y (j : Fin l → ℕ) => mixedGridPolynomial e (mixedDirectionIndex e ιe)
      C D label y order (max J (∑ i, j i)) (q u) j
    let pol := fun (u : Ω) y => jetConvolution (pol₀ u y) (fun j => MvPolynomial.C (torusJet (pureColumnValue e label y) (pureColumnFreq e ιe (freq u)) (fun i => (pureColumnWeight e ιe (freq u) i : F)) j))
    let w := fun u i => (gridWeight ιe (χ u) i : F)
    let jet := fun u (y : Y) => correctedTorusJet (Fin n) y.1.val N (label y.2.1).2.toMul
      (χ u) (ιe.symm (.inl ())) (markedWeight (Fin n) (χ u) (ιe.symm (.inl ())) (w u)) order
    let p := Equiv.prodCongr (Equiv.refl (JetIndex l J)) (mixedOrder ιe N)
    let raw := fun u => productJet J (fun y => jetConvolution (pol u y) (jet u y))
    let op := fun u => waveShear (productPerm l J (markAddEquiv b).toEquiv) (raw u)
    let left := fun r u => ((op (r,u)).map (eval (fun a => (x a : F)))).submatrix p p
    ∃ a : (Matrix (Fin l) (Fin l) (ZMod N))ˣ,
      Q484.CompareFull.Split.LocalModel (deg j : ℝ) loss (some accuracy) power₀ budget side cost a (globalFullTransform (fun _ : Fin power => M)
        (fun j => algebraMap K ℂ (origin j))) (orbitEmbedding τ gal).toRingHom divisionQ
        (fun _ => char₀) (fun j => algebraMap K F (origin j)) ζ left := by
  filter_upwards [chosenPurePhaseRetained hexp hs e ιe basis f i hi C t D hD hC scale hp hB d a d₀ k (a+1)
    loss accuracy cost budget hα hT hcost] with b hb
  intro side
  filter_upwards [hb side, pureNormFreq scale hα e ιe d₀,
    pureDirectionScale ιe (LinearMap.toMatrix' (basis.trans t).symm.toLinearMap) a scale,
    markScale scale ιe a,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with j hj hf hdir hmark hr
  intro R N rad bound prec s ℓ
  obtain ⟨hn,hl,hside₀,hm,run⟩ := hj
  refine ⟨hn,hl,hside₀,hm,?_⟩
  intro instN J Ω G Y F L instF instL algF algL algFL tower normF σ label hlab hinj ho order Q power₀
    q P hP b₀ nf tower₀ I₀ J₀ row col sc idx L₀ node τ gal hτ ζ char₀ hζ hroot hc hv origin hh chart
    freq χ x Ψ M ha hside hchart keep hmass hdeg hq hQ hord hQ' hz
  have hx : ∀ r, |(x r:ℝ)| ≤ (m j:ℝ)^a := by
    intro r
    rw [← Int.cast_natAbs]
    exact_mod_cast (signedSite_size row col sc idx node r).trans hz
  have hrad' : rad ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_rpow hr (by positivity))
  have hrad : 0 ≤ rad := by unfold rad; positivity
  obtain ⟨h1,hπ,hd⟩ := hdir x hx
  exact @run instN F L _ _ _ _ _ _ _ σ label hlab hinj ho order Q power₀ q χ freq P hP b₀ nf tower₀
    I₀ J₀ row col sc idx L₀ node τ gal hτ ζ char₀ hζ hroot hc hv origin hh chart ha hside hchart keep
    hmass hdeg hq hQ hord hQ' hx (paper_order_le (m j) k) (fun u => hf (freq u))
    (fun u => hmark x hx (freq u) _ hrad hrad') h1 hπ hd
#print axioms chosenPurePhaseBound
end Q484.QuantTheta.Split
