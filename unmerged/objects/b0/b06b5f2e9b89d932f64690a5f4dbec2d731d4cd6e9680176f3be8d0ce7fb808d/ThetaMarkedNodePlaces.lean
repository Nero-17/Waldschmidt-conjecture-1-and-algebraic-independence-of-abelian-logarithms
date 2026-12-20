import Q484.QuantFull.ThetaChartNodePlaces
import Q484.MixedFull.MarkGrid
import Q484.Readout.NodeFieldUniform
import Q484.OneEquation.IntegerSites
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
namespace Q484.QuantTheta
open Q484.Mixed
open Q484.ChartPhysical Q484.CompareFull Q484.TraceNext Q484.MovingCompare
open Q484.FourierCut Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase Q484.Scales
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
variable {Idx : Type} [Fintype Idx]

open Q484.Smooth Q484.Local Q484.PositiveSection MvPolynomial
open scoped Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 12000000
open Q484.Stopping Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Corners Q484.Compression Q484.General
open scoped Matrix Fin.CommRing
variable {n k : ℕ} {σ : Type} [Fintype σ] {seq deg : ℕ → ℕ}
local notation "l" => Fintype.card (Fin 1 × Letter (Fin n))


variable [NumberField K]
theorem markedNodePlaces {θ : ℝ} (ht : 0 < θ)
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (f : A.variety.left ⟶ space Idx K) (i : Idx) (hi₀ : f ⁻¹ᵁ U K i ≠ ⊥)
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (hk : 2 ≤ k)
    (scale : PaperScale seq deg)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (hΔ : ∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
      ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
        sectionValue C.U (Δ i s) y.toMul.left hy)
    (P : Fin n → σ → MvPolynomial σ K)
    (hP : letI := (sectionConstants C).toAlgebra
          ∀ i j, aeval C.coord (P i j) = Δ i (C.coord j)) :
    ∀ (d₀ : ℕ), ∀ᶠ b : ℕ in atTop, ∀ (E₀ accuracy C₀ : ℝ), 0 ≤ max (E₀+3) accuracy + 4 →
      ((d₀+8:ℕ):ℝ) ≤ C₀ → ∀ cGrid : ℝ, ∀ᶠ j₀ in atTop,
    let m := seq j₀
    let D := deg j₀
    let N := m ^ k
    let J := jetOrder m
    let R := smoothR m
    let prec₀ := (m:ℝ)*(D:ℝ)^((1+θ)*exponent l k)
    let T₀ := max (E₀+3) accuracy + 4
    let s₀ := ((d₀+6:ℕ):ℝ) + 1
    let Reg := Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊
    let Pairs := Reg × BoundedFrequency l m
    ∀ [NeZero N] {F : Type} [Field F] [Algebra K F],
    let Gr := FullGrid (Fin n) N
    let G := Multiplicative (Fin l → ZMod N)
    let A₀ := JetIndex l J × G
    let I₀ := JetIndex l J × (Fin l → Fin N)
    let width := ⌈prec₀ * R ^ (s₀ + T₀ + (k:ℝ) + 70 + ((b:ℝ)+1) + 1)⌉₊
    ∀ (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (hi : Function.Injective label)

    (q : Pairs → MvPolynomial (Unit ⊕ (Option (Fin n) × σ)) F)
    (cut : Pairs → ℕ)
    (hdeg : ∀ w, ((q w).totalDegree : ℝ) ≤ prec₀ * R^d₀)
    (hcut : ∀ w, (cut w : ℝ) ≤ prec₀ * R^d₀)

    (hq : ∀ ψ : F →ₐ[K] ℂ, ∀ w, simplexMass (MvPolynomial.map ψ.toRingHom (q w)) ≤ (2:ℝ)^(prec₀ * R^d₀)),
    let ord := fun x : JetIndex l J × Multiplicative Gr => (x.2.toAdd, (globalJetOrder (Multiplicative Gr) l J x).2)
    let jet := fun w => (((polyGridJet (jetIndices l J) (discLetter (flattenShift n) C label
      ((flattenShift n).symm (.inl ())) (Readout.shiftBlock (flattenShift n)) Δ (q w) (cut w) J)).map
        zeroSpecialize).submatrix ord ord)
    let equiv := divisionGridEquiv n N
    ∀ {Place : Type} (places : Finset Place) (perm : Place → Equiv.Perm A₀)
      (raw : Pairs → Matrix A₀ A₀ (MvPolynomial (Fin n) F))
      (_ : raw = fun w => pullNode equiv (jet w))
      (_ : ∀ v ∈ places, ∃ b : Fin n → ZMod N, perm v = nodePerm l J equiv (markGrid b).toEquiv),
    ∀ v ∈ places, ∀ (index : Fin n → Fin (⌊prec₀*R^cGrid⌋₊+1)) (ψ : F →ₐ[K] ℂ),
    let z := fun a => ((index a).val : ℤ)
    let M := fun _ : Fin k => (actualTangent (flattenShift n) e t *
      (actualNodeMatrix K (flattenShift n)).map
        (eval₂Hom (algebraMap K ℂ) (fun a => (z a : ℂ))))ᵀ
    let left := fun (r : Reg) (w : BoundedFrequency l m) =>
      (waveShear (perm v) (raw (r,w))).map
        (MvPolynomial.eval (fun a => (z a : F)))
    ∃ (g : (Matrix (Fin l) (Fin l) (ZMod N))ˣ),
    (∀ (r : Reg) (u : BoundedFrequency l m),
      let basis := signedColumns J (fun x : G => Q484.FourierCut.gridPoint (residuePoint (g.val.mulVec x.toAdd)))
        (symbolDirections (M r.1)) (frequency («N» := N) (fun i : JetIndex l J => i.val))
      ∃ (inv : Matrix I₀ A₀ ℂ) (err : Matrix A₀ A₀ ℂ) (B Z : Matrix I₀ I₀ ℂ),
      inv * basis = 1 ∧
      inv * ((left r u).map ψ.toRingHom - err) * basis = B + Z ∧
      (∀ x y, frequencyBox width ⌊R⌋₊ x ≠ frequencyBox width ⌊R⌋₊ y → B x y = 0) ∧
      Z.rank * ⌊R⌋₊^31 ≤ (2*l+2) * Fintype.card A₀ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(prec₀*R^T₀)) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ 2^(prec₀*R^C₀)) := by
  obtain ⟨B, degree, hB₀, hu⟩ := nodeFieldUniform P
  intro d₀
  filter_upwards [chartNodePlaces ht hexp hs e t f i hi₀ C hC ker hk scale d₀ degree B hB₀] with b hb
  intro E₀ accuracy C₀ hT hc cGrid
  filter_upwards [hb E₀ accuracy C₀ hT hc cGrid] with j₀ hnode
  intro m D N J R prec₀ T₀ s₀ Reg Pairs nz F field alg Gr G A₀ I₀ width
    label hi q cut hdeg hcut hq ord jet equiv
    Place places perm raw hraw hperm v hv index ψ
  have hadd : ∀ w ∈ places, ∃ s : Gr ≃+ Gr, perm w = nodePerm l J equiv s.toEquiv := by
    intro w hw
    obtain ⟨b,he⟩ := hperm w hw
    exact ⟨markGrid b, he⟩
  exact @hnode nz F field alg label hi Δ hΔ P hP (hu ψ).2 q cut hdeg hcut
    (fun φ => (hu φ).1) hq Place places perm raw hraw hadd v hv index ψ

#print axioms markedNodePlaces
end Q484.QuantTheta

