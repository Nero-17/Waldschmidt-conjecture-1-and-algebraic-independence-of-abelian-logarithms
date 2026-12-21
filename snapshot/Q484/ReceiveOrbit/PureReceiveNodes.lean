import Q484.ReceiveOrbit.PureAllRetainedRows
import Q484.ReceiveOrbit.PureNorm
import Q484.ReceiveOrbit.GridCoord
import Q484.ReceiveOrbit.DirectionScale
import Q484.ReceiveOrbit.MarkScale
import Q484.ReceiveOrbit.ReceiveCost
import Q484.ChartPhysical.PaperRankScale
import Q484.Scales.UniformTower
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
open Q484.CompareFull
def PureReceiveNodesAt [NumberField K]
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    {n dim l : ℕ} {ρ T : Type} [Fintype ρ] [Fintype T] [DecidableEq T]
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ]
      (Fin n → ℂ))
    (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
    (power d d₀ k b m deg : ℕ) (α T' B C₀ cGrid : ℝ) : Prop :=
    let R := smoothR m
    let N := m ^ power
    let J := jetOrder m
    let prec := precision α m deg
    let sz := ⌊prec * R^cGrid⌋₊+1
    let s := ((d₀+7+2+6:ℕ):ℝ) + 1
    let ℓ := ⌈prec * R ^ (s + T' + (k : ℝ) + 70 + ((b:ℝ)+1) + 1)⌉₊
    let ε := (2:ℝ)^(-(prec * R^T'))
    let W := (2:ℝ)^(prec * R^C₀)
    ∀ [NeZero N],
      ∀ {F Ω L : Type} [Field F] [Field L] [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L] [Normal K F]
    (σ : L →ₐ[K] ℂ) (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hlab : ∀ w, vectorEmbedding E T (restrictPoints E.total (embeddingArrow σ))
      σ.toRingHom (vectorTower E T F L (label w)) =
      periodValue (complexProductExp (exp.comp basis.toLinearMap.toAddMonoidHom)) N w)
    (hinj : Function.Injective label) (ho : ∀ z, N • z = 0 → ∃ v, label v = z)
    (order Q : ℕ) (q : Ω → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F) 
    (freq : Ω → Q484.CompareFull.BoundedFrequency l m)
    (P : Fin n → ρ → MvPolynomial ρ K)
    (hP : letI := (sectionConstants C).toAlgebra
          ∀ i j, aeval C.coord (P i j) = D i (C.coord j))
    (chart : Finset (FullGrid (Fin n ⊕ T) N)),
    let Ψ := LinearMap.toMatrix' (basis.trans t).symm.toLinearMap
    let χ := fun u => sourceTorusFreq ιe (freq u)
    chart.card * ⌊R⌋₊^40 ≤ Fintype.card (FullGrid (Fin n ⊕ T) N) →
    (∀ y ∉ chart, mixedKeep C (fun j : Option (Fin dim) => (gridBlock 0 label y (j.map e)).1)) →
          (∀ τ : F →+* ℂ, ∀ r t, simplexMass (MvPolynomial.map τ (mixedFullField e P r t)) ≤ B) →
          (∀ r t, (mixedFullField (F := F) e P r t).totalDegree ≤ d) →
          (∀ u (τ : F →+* ℂ), simplexMass (MvPolynomial.map τ (q u)) ≤ (2:ℝ)^(prec * R^d₀)) →
          (∀ u, (q u).totalDegree ≤ Q) → (order:ℝ) ≤ prec * R^d₀ → (Q:ℝ) ≤ prec * R^d₀ →
    ∀ (shift : Fin n ⊕ T → ZMod N) (i : (Fin n ⊕ T) → Fin sz) (φ : F →ₐ[K] ℂ),
    let x := fun a => ((i a).val : ℤ)
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix (fun a => (x a : ℂ))).submatrix ιe ιe)ᵀ
    ∃ h : (Matrix (Fin l) (Fin l) (ZMod N))ˣ, ∀ u : Ω,
      AnalyticRow J m ℓ ⌊R⌋₊ φ.toRingHom (fun i => (x i : F)) h M (mixedOrder ιe N)
        (markAddEquiv shift).toEquiv
        (fun y => Q484.Mixed.jetConvolution
          (fun j => mixedGridPolynomial e (mixedDirectionIndex e ιe) C D label y order
            (max J (∑ i, j i)) (q u) j)
          (fun j => MvPolynomial.C (torusJet (pureColumnValue e label y) (pureColumnFreq e ιe (freq u))
            (fun i => (pureColumnWeight e ιe (freq u) i : F)) j)))
        (fun y => y.1.val) (fun y => (label y.2.1).2.toMul)
        (χ u) (ιe.symm (.inl ())) (fun i => (gridWeight ιe (χ u) i : F)) order ε W

theorem pureReceiveNodes [NumberField K]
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
    {α T' B : ℝ} (hα : 0 ≤ α) (hT : 0 ≤ T') (hB : 0 ≤ B) (d d₀ k : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ C₀ cGrid : ℝ, ((d₀+18:ℕ):ℝ) ≤ C₀ → ∀ᶠ j in atTop,
      PureReceiveNodesAt (exp := exp) e ιe basis C t D power d d₀ k b (m j) (deg j) α T' B C₀ cGrid := by
  filter_upwards [pureAllRetainedRows hexp hs e ιe basis f i hi C t D hD hC scale hp hα hT hB d 2 d₀ k 3] with b hb
  intro C₀ cGrid hc
  filter_upwards [hb, pureNormFreq scale hα e ιe d₀, gridCoordReal scale α cGrid,
    pureDirectionScale ιe (LinearMap.toMatrix' (basis.trans t).symm.toLinearMap) 2 scale,
    markScale scale ιe 2, receiveCost scale hp hα hT l d₀ k hc,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with j hj hf hcoord hdir hmark hcost hr
  obtain ⟨_, _, hrad, _, _, run⟩ := hj
  unfold PureReceiveNodesAt
  intro R N J prec sz s ℓ ε W nz F Ω L _ _ _ _ _ _ _ σ label hlab hinj ho order Q q freq P hP chart
    Ψ χ hchart keep hmass hdeg hq hQ hord hQ' shift i₀ φ x M
  have hx : ∀ r, |(x r:ℝ)| ≤ (m j:ℝ)^2 := fun r => hcoord (i₀ r)
  have hrad' : (R ^ ((b : ℝ) + 1))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_rpow hr (by positivity))
  obtain ⟨h1,hπ,hv⟩ := hdir x hx
  obtain ⟨hε,hW⟩ := @hcost nz
  exact @run nz F Ω L _ _ _ _ _ _ _ σ label hlab hinj ho J order Q ε W q χ freq P hP shift x φ chart
    hchart keep hε hW hmass hdeg hq hQ hord hQ' hx (paper_order_le (m j) k)
    (fun u => hf (freq u)) (fun u => hmark x hx (freq u) _ hrad hrad') h1 hπ hv

#print axioms pureReceiveNodes
end Q484.QuantTheta
