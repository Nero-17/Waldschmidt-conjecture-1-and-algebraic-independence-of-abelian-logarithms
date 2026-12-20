import Q484.QuantFull.ThetaChartNodeScale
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


theorem integerSitesAt {m D : ℕ → ℕ} (scale : PaperScale m D) (a : ℝ) (c : ℝ) :
    ∀ᶠ r in atTop,
      let size := ⌊(m r : ℝ)*(D r : ℝ)^a*smoothR (m r)^c⌋₊ + 1
      (m r : ℝ)*(D r : ℝ)^a*smoothR (m r)^c < size ∧
      Function.Injective (fun j : Fin size => (j.val : ℤ)) ∧
      ∀ j : Fin size, (j.val : ℤ).natAbs ≤ m r ^ 3 := by
  filter_upwards [(scale.D_m a zero_lt_one).bound zero_lt_one,
    ((scale.R_D c zero_lt_one).trans (scale.D_m 1 zero_lt_one)).bound zero_lt_one]
    with r hD hR
  have hpos := (smoothR_pos (m r)).le
  simp only [Real.rpow_one, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) _) _),
    abs_of_nonneg (Real.rpow_nonneg hpos _)] at hD hR
  have bound : (m r : ℝ)*(D r : ℝ)^a*smoothR (m r)^c ≤ (↑(m r ^ 3) : ℝ) := by
    rw [Nat.cast_pow]
    calc
      _ ≤ (m r : ℝ) * (m r : ℝ) * (m r : ℝ) := by gcongr
      _ = _ := by ring
  intro size
  refine ⟨?_,?_,?_⟩
  · unfold size
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  · intro a b h
    exact Fin.ext (Int.ofNat_inj.mp h)
  · intro j
    rw [Int.natAbs_natCast]
    exact (Nat.le_of_lt_succ j.isLt).trans (Nat.floor_le_of_le bound)

variable [NumberField K]
theorem chartNodeGrid {θ : ℝ} (ht : 0 < θ)
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (f : A.variety.left ⟶ space Idx K) (i : Idx) (hi₀ : f ⁻¹ᵁ U K i ≠ ⊥)
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base σ)
    (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (hk : 2 ≤ k)
    (scale : PaperScale seq deg) :
    ∀ (d₀ degree : ℕ) (B : ℝ), 0 ≤ B → ∀ᶠ b : ℕ in atTop, ∀ (E₀ accuracy C₀ : ℝ), 0 ≤ max (E₀+3) accuracy + 4 →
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
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (hΔ : ∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
      ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
        sectionValue C.U (Δ i s) y.toMul.left hy)
    (P : Fin n → σ → MvPolynomial σ K)
    (hP : letI := (sectionConstants C).toAlgebra
          ∀ i j, aeval C.coord (P i j) = Δ i (C.coord j))
    (hd : ∀ i j, (nodeField (F := F) P i j).totalDegree ≤ degree)
    (q : Pairs → MvPolynomial (Unit ⊕ (Option (Fin n) × σ)) F)
    (cut : Pairs → ℕ)
    (hdeg : ∀ w, ((q w).totalDegree : ℝ) ≤ prec₀ * R^d₀)
    (hcut : ∀ w, (cut w : ℝ) ≤ prec₀ * R^d₀)
    (s : Gr ≃+ Gr),
    ∀ (index : Fin n → Fin (⌊prec₀*R^cGrid⌋₊+1)) (ψ : F →ₐ[K] ℂ),
    ∀ (_ : ∀ i j, simplexMass (MvPolynomial.map ψ.toRingHom (nodeField P i j)) ≤ B)
      (_ : ∀ w, simplexMass (MvPolynomial.map ψ.toRingHom (q w)) ≤ (2:ℝ)^(prec₀ * R^d₀)),
    let z := fun a => ((index a).val : ℤ)
    let M := fun _ : Fin k => (actualTangent (flattenShift n) e t *
      (actualNodeMatrix K (flattenShift n)).map
        (eval₂Hom (algebraMap K ℂ) (fun a => (z a : ℂ))))ᵀ
    let ord := fun x : JetIndex l J × Multiplicative Gr => (x.2.toAdd, (globalJetOrder (Multiplicative Gr) l J x).2)
    let raw := fun w => (((polyGridJet (jetIndices l J) (discLetter (flattenShift n) C label
      ((flattenShift n).symm (.inl ())) (Readout.shiftBlock (flattenShift n)) Δ (q w) (cut w) J)).map
        zeroSpecialize).submatrix ord ord)
    let equiv := divisionGridEquiv n N
    let left := fun (r : Reg) (w : BoundedFrequency l m) =>
      (waveShear (nodePerm l J equiv s.toEquiv) (pullNode equiv (raw (r,w)))).map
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
  have hα : 0 ≤ (1+θ)*exponent l k / 2 := by unfold exponent; positivity
  obtain ⟨_,hp⟩ := chartNodeScale hα hexp hs e t f i hi₀ C hC ker hk scale 0 3
  intro d₀ degree B hB₀
  filter_upwards [hp d₀ degree B hB₀] with b hb
  intro E₀ accuracy C₀ hT hc cGrid
  filter_upwards [hb E₀ accuracy C₀ hT hc, integerSitesAt scale ((1+θ)*exponent l k) cGrid] with j₀ hnode hsites
  have hprec : ∀ m D : ℕ, precision ((1+θ)*exponent l k / 2) m D =
      (m:ℝ)*(D:ℝ)^((1+θ)*exponent l k) := by
    intro m D
    unfold precision
    rw [show 2*((1+θ)*exponent l k / 2) = (1+θ)*exponent l k by ring]
  simp only [hprec] at hnode
  intro m D N J R prec₀ T₀ s₀ Reg Pairs nz F field alg Gr G A₀ I₀ width
    label hi Δ hΔ P hP hd q cut hdeg hcut s index ψ hB hq z
  obtain ⟨g,_,_,_,_,_,boxes⟩ := @hnode nz F field alg label ψ hi z
    (fun a => hsites.2.2 (index a)) Δ hΔ P hP hB hd q cut hq hdeg hcut s
  exact ⟨g,boxes⟩

#print axioms chartNodeGrid
end Q484.QuantTheta

