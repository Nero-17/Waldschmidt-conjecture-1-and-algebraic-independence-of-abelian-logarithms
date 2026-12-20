import Q484.MixedFull.OriginalNodePlaces
import Q484.MixedFull.OriginalNodeCorrection
import Q484.MixedFull.LiftFamily
import Q484.MixedFull.MarkGridPerm
import Q484.MixedFull.MarkGrid
import Q484.Readout.NodeFieldUniform
import Q484.OneEquation.IntegerSites
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
namespace Q484.Mixed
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
open NumberField IsDedekindDomain Q484.Criterion Q484.ReceivingFull
theorem originalNodeLift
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
    let prec₀ := precision (exponent l k) m D
    let T₀ := max (E₀+3) accuracy + 4
    let s₀ := ((d₀+6:ℕ):ℝ) + 1
    let Reg := Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊
    let Pairs := Reg × BoundedFrequency l m
    ∀ [NeZero N] {F : Type} [Field F] [NumberField F] [Algebra K F],
    let Gr := FullGrid (Fin n) N
    let G := Multiplicative (Fin l → ZMod N)
    let A₀ := JetIndex l J × G
    let I₀ := JetIndex l J × (Fin l → Fin N)
    let width := ⌈prec₀ * R ^ (s₀ + T₀ + (k:ℝ) + 70 + ((b:ℝ)+1) + 1)⌉₊
    ∀ (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (hi : Function.Injective label)

    (q : BoundedAlphabet Reg l m → MvPolynomial (Unit ⊕ (Option (Fin n) × σ)) F)
    (cut : ℕ)
    (hdeg : ∀ w, ((q w).totalDegree : ℝ) ≤ prec₀ * R^d₀)
    (hcut : (cut : ℝ) ≤ prec₀ * R^d₀)

    (hq : ∀ ψ : F →ₐ[K] ℂ, ∀ w, simplexMass (MvPolynomial.map ψ.toRingHom (q w)) ≤ (2:ℝ)^(prec₀ * R^d₀)),
    ∀ (place : Ideal (𝓞 K)) [place.IsMaximal]
      (offset : ↥(primesOverFinset place (𝓞 F)) → Fin n → ZMod N),
    let idx := globalJetOrder Gr l J
    let a := fun u => discLetter (flattenShift n) C label ((flattenShift n).symm (.inl ()))
      (Readout.shiftBlock (flattenShift n)) Δ (q u) cut J
    let original := boundedExtension m (fun _ : Unit => fun u =>
      shiftedJet (jetIndices l J) idx 1 (fun x j => zeroSpecialize (a u x j))) ()
    let raw := fun w : Pairs => pullNode (divisionGridEquiv n N) (original (trueIndex (nodeDigit w)))
    let perm := markGridPerm offset l J
    let places := primesOverFinset place (𝓞 F)
    let Y := JetIndex l J × Multiplicative Gr
    let re : A₀ ≃ Y := Equiv.prodCongr (Equiv.refl (JetIndex l J)) (divisionGridEquiv n N)
    let raw₀ : Pairs → Matrix Y Y (MvPolynomial (Fin n) F) := fun w : Pairs => original (trueIndex (nodeDigit w))
    let π := discJetPerm offset l J
    ∀ [Nonempty A₀] (p : ℕ) [Fact p.Prime] (Kv : ↥places → Type) [∀ v, NormedField (Kv v)]
      [∀ v, IsUltrametricDist (Kv v)] [∀ v, NormedAlgebra ℚ_[p] (Kv v)]
      (embed : ∀ v, F →+* Kv v) (point : ∀ v, Fin n → Kv v)
      (prime : ↥places → HeightOneSpectrum (𝓞 F))
      (_ : ∀ v a, ‖embed v a‖ ≤ 1 → (prime v).valuation F a ≤ 1)
      (_ : ∀ v, DenseRange (embed v)) (fw : complexBallApproximation F)
      (Z : Pairs → Matrix Y Y F) (proj trim : Matrix Y Y F)
      (bad : ↥places → Pairs → Finset Y) (deleted : ℕ) (H cost b₀ : ℝ),
    let limit := prec₀ * R ^ (b₀-1)
    let sample₀ := fun (v : ↥places) w => ((waveShear (π v.val) (raw₀ w)).map
      (MvPolynomial.map (embed v))).map (MvPolynomial.eval (point v))
    0 ≤ H → 0 ≤ prec₀ →
    (∀ w i j, (raw₀ w i j).totalDegree ≤ ⌊prec₀ * R ^ b₀⌋₊) →
    (∀ v w, (bad v w).card ≤ deleted) →
    (∀ v w i j, ‖embed v ((Z w * proj) i j)‖ ≤ (2:ℝ)^H) →
    (∀ w (τ : F →+* ℂ) i j d,
      ‖τ (((raw₀ w * trim.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) : Matrix Y Y (MvPolynomial (Fin n) F)) i j).coeff d)‖ ≤ (2:ℝ)^limit) →
    jointEnvelope (K := F) (fun z => ∃ w i j d,
      ((raw₀ w * trim.map (MvPolynomial.C : F →+* MvPolynomial (Fin n) F) : Matrix Y Y (MvPolynomial (Fin n) F)) i j).coeff d = z) cost →
    (∀ v w i, i ∉ bad v w → ∀ j, ‖embed v (Z w i j) - sample₀ v w i j‖ ≤ (2:ℝ)^(-40*prec₀)) →
    (∀ v w i j, ‖(sample₀ v w * (waveShear (π v.val) trim).map (embed v)) i j‖ ≤ (2:ℝ)^H) →
    let Z' := fun w => (Z w).submatrix re re
    let proj' := proj.submatrix re re
    let trim' := trim.submatrix re re
    let a₁ := ⌈H / (Real.log p / Real.log 2)⌉₊
    let a₂ := 2 * a₁ + ⌈40 * prec₀ / (Real.log p / Real.log 2)⌉₊ + 1
    ∃ lift : Ideal (𝓞 F) → Pairs → Matrix A₀ A₀ F,
    let replacement := fun v u => rightGrid (perm v) (raw u) trim' (lift v u)
    (∀ (v : ↥places) u i j (τ : F →+* ℂ), ‖τ (lift v.val u i j)‖ ≤
      (Fintype.card A₀ : ℝ) * (Real.exp (ballThreshold F) * (p:ℝ)^a₂ / (p:ℝ)^a₁)^2) ∧
    jointEnvelope (K := F) (fun z => ∃ s : ↥places × Pairs, ∃ i j d,
      (replacement s.1.val s.2 i j).coeff d = z)
      (cost + (2 * (a₁:ℝ) * Real.log p + Real.log (max 1 ((Fintype.card A₀ : ℝ) *
        (Real.exp (ballThreshold F) * (p:ℝ)^a₂ / (p:ℝ)^a₁)^2))) + Real.log 2) ∧
    (∀ v ∈ places, ∀ w i j, (replacement v w i j).totalDegree ≤ ⌊prec₀ * R ^ b₀⌋₊) ∧
    (∀ v w i j, ‖embed v (((Z w * proj).submatrix re re) i j) -
      MvPolynomial.eval (point v) (MvPolynomial.map (embed v) (replacement v.val w i j))‖ ≤ (2:ℝ)^(-40*prec₀)) ∧
    (∀ v ∈ places, ∀ w (x : Fin n → F) (τ : F →+* ℂ),
      (((replacement v w).map (MvPolynomial.eval x)).map τ -
        ((waveShear (perm v) (raw w)).map (MvPolynomial.eval x)).map τ).rank ≤
        deleted + (1 - proj).rank + 2 * (1 - trim).rank) ∧
    ∀ v ∈ primesOverFinset place (𝓞 F), ∀ (index : Fin n → Fin (⌊prec₀*R^cGrid⌋₊+1)) (ψ : F →ₐ[K] ℂ),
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
  intro d₀
  filter_upwards [originalNodeCorrection hexp hs e t f i hi₀ C hC ker hk scale Δ hΔ P hP d₀] with b hb
  intro E₀ accuracy C₀ hT hc cGrid
  filter_upwards [hb E₀ accuracy C₀ hT hc cGrid] with j₀ hnode
  intro m D N J R prec₀ T₀ s₀ Reg Pairs nz F field nf alg Gr G A₀ I₀ width
    label hi q cut hdeg hcut hq place hm offset idx a original raw perm
    places Y re raw₀ π ne p hp Kv kf ku ka embed point prime compat dense fw Z proj trim bad deleted H cost b₀
    limit sample₀ hH hp₀ hd hbad hz arch env ht htrim Z' proj' trim' a₁ a₂
  obtain ⟨orig,pm,dr,ur,nr,ar,tt,tc,je,rp,rt,node⟩ :=
    @hnode nz F field nf alg label hi q cut hdeg hcut hq place hm offset Kv kf
      embed point Z proj trim bad deleted H cost b₀ hd hbad hz arch env ht htrim
  obtain ⟨lift,hl,hj,hdeg',he,hr⟩ := liftFamily p places Kv embed point prime compat dense fw
    perm raw Z' proj' trim' orig deleted ⌊prec₀ * R ^ b₀⌋₊ H prec₀ cost hH hp₀ dr ur nr tt tc je
  refine ⟨lift,hl,hj,hdeg',?_,?_,node⟩
  · intro v w i j
    rw [pm w]
    exact he v w i j
  · intro v hv w x τ
    exact (hr v hv w x τ).trans (by rw [rp,rt])

#print axioms originalNodeLift
end Q484.Mixed

