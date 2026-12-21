import Q484.ReceiveOrbit.PureGridRows
import Q484.ReceiveOrbit.RetainedLinear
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
theorem pureAllRetainedRows [NumberField K]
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
    {α T' B : ℝ} (hα : 0 ≤ α) (hT : 0 ≤ T') (hB : 0 ≤ B) (d a d₀ k e₁ : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ j in atTop,
      let R := smoothR (m j)
      let N := m j ^ power
      let eta := 8 * (R ^ b)⁻¹
      let rad := (R ^ ((b : ℝ) + 1))⁻¹
      let bound := (2 : ℝ)^⌈R^2⌉₊
      let prec := precision α (m j) (deg j)
      let H := ⌈prec * R ^ ((d₀+7+2+6:ℕ):ℝ)⌉₊
      let s := ((d₀+7+2+6:ℕ):ℝ) + 1
      let bits := ⌈prec * R ^ (s + T' + (k : ℝ) + 70)⌉₊
      let ℓ := ⌈prec * R ^ (s + T' + (k : ℝ) + 70 + ((b:ℝ)+1) + 1)⌉₊
      0 < N ∧ 0 < eta ∧ 0 ≤ rad ∧ 1 ≤ bound ∧ rad ≤ eta ∧ ∀ [NeZero N],
      ∀ {F Ω L : Type} [Field F] [Field L] [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L] [Normal K F]
    (σ : L →ₐ[K] ℂ) (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hlab : ∀ w, vectorEmbedding E T (restrictPoints E.total (embeddingArrow σ))
      σ.toRingHom (vectorTower E T F L (label w)) =
      periodValue (complexProductExp (exp.comp basis.toLinearMap.toAddMonoidHom)) N w)
    (hinj : Function.Injective label) (ho : ∀ z, N • z = 0 → ∃ v, label v = z)
    (J order Q : ℕ) (ε W : ℝ) (q : Ω → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F) (χ : Ω → T → ℤ)
    (freq : Ω → Q484.CompareFull.BoundedFrequency l (m j))
    (P : Fin n → ρ → MvPolynomial ρ K)
    (hP : letI := (sectionConstants C).toAlgebra
          ∀ i j, aeval C.coord (P i j) = D i (C.coord j))
    (b : Fin n ⊕ T → ZMod N) (x : Fin n ⊕ T → ℤ) (φ : F →ₐ[K] ℂ)
    (chart : Finset (FullGrid (Fin n ⊕ T) N)),
    let Ψ := LinearMap.toMatrix' (basis.trans t).symm.toLinearMap
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix (fun i => (x i : ℂ))).submatrix ιe ιe)ᵀ
    chart.card * ⌊R⌋₊^40 ≤ Fintype.card (FullGrid (Fin n ⊕ T) N) →
    (∀ y ∉ chart, mixedKeep C (fun j : Option (Fin dim) => (gridBlock 0 label y (j.map e)).1)) →
    (Fintype.card (JetIndex l J × Multiplicative (Fin l → ZMod N)):ℝ)*(1/2:ℝ)^bits ≤ ε →
    (2*(m j:ℝ)^2+1)^l * 2^H ≤ W →
          (∀ τ : F →+* ℂ, ∀ r t, simplexMass (MvPolynomial.map τ (mixedFullField e P r t)) ≤ B) →
          (∀ r t, (mixedFullField (F := F) e P r t).totalDegree ≤ d) →
          (∀ u (τ : F →+* ℂ), simplexMass (MvPolynomial.map τ (q u)) ≤ (2:ℝ)^(prec * R^d₀)) →
          (∀ u, (q u).totalDegree ≤ Q) → (order:ℝ) ≤ prec * R^d₀ → (Q:ℝ) ≤ prec * R^d₀ →
          (∀ r, |(x r:ℝ)| ≤ (m j:ℝ)^a) → J ≤ m j * ⌈R⌉₊ ^ (k+65) →
          (∀ u, ‖pureColumnLinear e ιe (freq u) + torusGridLinear ιe (χ u)‖ ≤ prec * R^(d₀+7)) →
          (∀ u, 1 + ‖markLinear ιe‖ * ‖∑ r, (χ u r : ℂ) * (x (.inr r) : ℂ)‖ *
            (1 + rad) ≤ bound) →
          1 ≤ (m j:ℝ)^e₁ → 2 * Real.pi ≤ (m j:ℝ)^e₁ →
          (∀ r, (∑ t, ‖symbolDirections M r t‖) * (2 * Real.pi) ≤ (m j:ℝ)^e₁) →
    ∃ h : (Matrix (Fin l) (Fin l) (ZMod N))ˣ, ∀ u : Ω,
      AnalyticRow J (m j) ℓ ⌊R⌋₊ φ.toRingHom (fun i => (x i : F)) h M (mixedOrder ιe N)
        (markAddEquiv b).toEquiv
        (fun y => Q484.Mixed.jetConvolution
          (fun j => mixedGridPolynomial e (mixedDirectionIndex e ιe) C D label y order
            (max J (∑ i, j i)) (q u) j)
          (fun j => MvPolynomial.C (torusJet (pureColumnValue e label y) (pureColumnFreq e ιe (freq u))
            (fun i => (pureColumnWeight e ιe (freq u) i : F)) j)))
        (fun y => y.1.val) (fun y => (label y.2.1).2.toMul)
        (χ u) (ιe.symm (.inl ())) (fun i => (gridWeight ιe (χ u) i : F)) order ε W := by
  filter_upwards [mixedRetainedLinear hexp hs e ιe basis f i hi C hC scale hp hα hT hB d a d₀ k e₁] with b hb
  filter_upwards [hb] with j hj
  intro R N eta rad bound prec H s bits ℓ
  obtain ⟨hn, he, hr, hw, hrad, hgrid⟩ := hj
  refine ⟨hn, he, hr, hw, hrad, ?_⟩

  intro instN F Ω L instF instL algF algL algFL tower normF σ label hlab hinj ho J order Q ε W q χ freq P hP b₀ x φ chart Ψ M
  intro hchart keep hε hW hmass hdeg hq hQ hord hQ' hx hJ hχ hmark h1 hπ hv
  obtain ⟨cut, S, hcut, htube, balls, ret⟩ := hgrid
  exact pureGridRows C hexp t D hD e ιe basis σ label hlab hinj ho J (m j) ℓ ⌊R⌋₊ order ε W
    q χ freq P hP b₀ x φ chart cut S eta H bits rad bound hchart hcut keep he hr hw balls
    hε hW htube (ret P q χ (fun u => pureColumnLinear e ιe (freq u) + torusGridLinear ιe (χ u)) x φ J order Q (symbolDirections M) hmass hdeg hq hQ hord hQ' hx hJ hχ hmark h1 hπ hv)

#print axioms pureAllRetainedRows
end Q484.QuantTheta
