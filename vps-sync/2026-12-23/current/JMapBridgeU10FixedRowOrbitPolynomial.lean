import U10FixedComplexPeriodRow
import U10OrbitFrequencyTransport
import Q484.QuantFull.UniformRowsAt
import Q484.QuantFull.DyadicTowerHeight

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.OneEquation
open Q484.Main Q484.Stopping Q484.Geometry Q484.Readout Q484.U3Common Q484.Mixed Q484.Smooth Matrix
open Q484.Quant Q484.Corners Q484.Tensor Q484.QuantTheta Q484.ChartPhysical
open Q484.Division Q484.Local Q484.ChartFull Q484.Scales Q484.PositiveSection
open Q484.Projection Q484.Projection.ProjectiveChart Q484.TangentBase Q484.Spread Q484.Arch
open Q484.ReceivingFull Q484.CompareFull Q484.Tubes Q484.FourierCut
open Q484.MovingCompare NumberField
attribute [local instance] sectionAlgebra
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)

private theorem u10CompareRootFamilies {L : Type} [Field L] {N d : ℕ} [NeZero N]
    {J : Type} (σ τ : L →+* ℂ) (z w : L)
    (hz : σ z = ZMod.stdAddChar (1 : ZMod N)) (hr : z ^ N = 1)
    (hw : τ w = ZMod.stdAddChar (1 : ZMod N))
    (χ ψ : J → Multiplicative (Fin d → ZMod N) → Multiplicative (Fin d → ZMod N) →* Lˣ)
    (hχ : ∀ j x y, (χ j x y : L) = z ^ (dotProduct x.toAdd y.toAdd).val)
    (hψ : ∀ j x y, (ψ j x y : L) = w ^ (dotProduct x.toAdd y.toAdd).val) :
    ∃ κ : (ZMod N)ˣ, τ z = ZMod.stdAddChar κ.val ∧ w ^ κ.val.val = z ∧
      ∀ j x y, (χ j x y : L) = (ψ j x y : L) ^ κ.val.val := by
  obtain ⟨κ,hκ,_⟩ := shiftStandardUnit σ z hr (divisionRoot_exp σ z hz) τ
  obtain ⟨w',hw',e,_⟩ := globalSignedRoot_exists κ τ z hκ
  have same : w = w' := τ.injective (hw.trans hw'.symm)
  have back : w ^ κ.val.val = z := by rw [same,e]
  refine ⟨κ,hκ,back,?_⟩
  intro j x y
  rw [hχ,hψ,← back,← pow_mul,← pow_mul,mul_comm]

/-- Actual polynomial row, including both torus factors, before applying any embedding. -/
def u10FixedRowVals {K F : Type} [Field K] [Field F] [Algebra K F]
    {A : AbelianVariety K} (E : VectorExtension A)
    {n dim l N m : ℕ} [NeZero N] {chartIdx : Type} [Fintype chartIdx]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base chartIdx)
    (bix : Fin dim ≃ Fin n ⊕ Empty) (e : Fin l ≃ Letter (Fin n ⊕ Empty))
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (Q₀ : vectorPoints E Empty F)
    (label : (Fin n ⊕ Empty → ZMod N) →+ vectorPoints E Empty F)
    (poly : BoundedFrequency l m → MvPolynomial (Unit ⊕ (Option (Fin dim) × chartIdx)) F)
    (freq : BoundedFrequency l m) (y : FullGrid (Fin n ⊕ Empty) N) : (Fin l → ℕ) → F :=
  let b₁ := letterCoeff (poly freq)
    (mixedCoordinates bix (mixedDirectionIndex bix e) C D ((y.1.val : F) / N)
      (fun i => (gridBlock Q₀ label y (i.map bix)).1))
  let extra := torusJet (pureColumnValue bix label y) (pureColumnFreq bix e freq)
    (fun i => (pureColumnWeight bix e freq i : F))
  let tor := torusJet (gridTorus label Q₀ y) (sourceTorusFreq e freq)
    (fun i => (gridWeight e (sourceTorusFreq e freq) i : F))
  Q484.Mixed.jetConvolution (Q484.Mixed.jetConvolution b₁ extra) tor

/-- The row permutation and the change of labels use the same invertible matrix. -/
def U10FixedRowRelabel {F : Type} [Field F] {k n l N : ℕ} [NeZero N]
    {β : Type} [Fintype β] (e : Fin l ≃ Letter (Fin n ⊕ Empty))
    (S : AddSubgroup ((Fin k → Fin l) → ZMod N))
    (τ : F →+* ℂ) (κ : (ZMod N)ˣ)
    (χ : Fin k × β → Multiplicative (Fin l → ZMod N) →
      Multiplicative (Fin l → ZMod N) →* Fˣ)
    (g : (Matrix (Fin l) (Fin l) (ZMod N))ˣ)
    (perm : Equiv.Perm (FullGrid (Fin n ⊕ Empty) N)) : Prop :=
  let row := fun y : FullGrid (Fin n ⊕ Empty) N => globalRow y.1.val y.2.1 y.2.2
  let q : Fin k × β → Multiplicative (Fin l → ZMod N) → Fin l → ZMod N := divisionQ
  let q' := globalFrequencies κ (↑g⁻¹) q
  (∀ y, g.val.mulVec (row y ∘ e) = row (perm y) ∘ e) ∧
  (∃ h : Subtype (allowedLabels β (S : Set ((Fin k → Fin l) → ZMod N))) ≃
    Subtype (allowedLabels β (relabelGroup g S : Set ((Fin k → Fin l) → ZMod N))),
    ∀ z, (h z).val = globalRelabel κ g.val z.val) ∧
  ∀ j, Function.Bijective (q' j) ∧
    ∀ x y (z : ℤ), τ ((χ j x (Multiplicative.ofAdd (row y ∘ e)) : F)^z) =
      ZMod.stdAddChar (dotProduct (q' j x) (row (perm y) ∘ e))^z

/-- All heights and all conjugate orbit estimates are attached to one polynomial family. -/
def U10FixedRowData {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsScalarTower ℚ K F] {A : AbelianVariety K} (E : VectorExtension A)
    {n dim l N m k : ℕ} [NeZero N] {chartIdx : Type} [Fintype chartIdx]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base chartIdx)
    (bix : Fin dim ≃ Fin n ⊕ Empty) (e : Fin l ≃ Letter (Fin n ⊕ Empty))
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (Q₀ : vectorPoints E Empty F)
    (label : (Fin n ⊕ Empty → ZMod N) →+ vectorPoints E Empty F)
    (M : Matrix (Fin l) (Fin l) ℂ) (target : ℝ) (s d b : ℕ) (P : ℝ)
    (reps : Finset (F →ₐ[ℚ] ℂ)) (periodRow : ↥reps → Prop)
    (ρ₀ : ↥reps) (im ζ : F) {β : Type} [Fintype β]
    (χ : Fin k × β → Multiplicative (Fin l → ZMod N) →
      Multiplicative (Fin l → ZMod N) →* Fˣ)
    (S : AddSubgroup ((Fin k → Fin l) → ZMod N)) : Prop :=
  letI := vectorAction E Empty F
  let r := smoothR m
  let H := (m:ℝ)*r^(d+3)
  let len := ⌈P * r ^ towerCutExponent s d b⌉₊
  ∃ (hi : Function.Injective label)
    (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
    (hf : ∀ gal : F ≃ₐ[K] F, gal • (N • Q₀) = N • Q₀)
    (bits : ℕ) (bad : Finset (FullGrid (Fin n ⊕ Empty) N))
    (poly : BoundedFrequency l m → MvPolynomial (Unit ⊕ (Option (Fin dim) × chartIdx)) F),
    (bits:ℝ) ≤ H ∧ bad.card * ⌊r⌋₊ ^ 40 ≤ Fintype.card (FullGrid (Fin n ⊕ Empty) N) ∧
    (∀ y ∉ bad, mixedKeep C (fun j : Option (Fin dim) => (gridBlock Q₀ label y (j.map bix)).1)) ∧
    (∀ w, (poly w).totalDegree ≤ ⌊H⌋₊) ∧
    (∀ w j, ∃ c u : ℤ, (2 : F)^bits * (poly w).coeff j = (c:F) + (u:F)*im) ∧
    (∀ w (τ : F →+* ℂ), Real.log (1 + ∑ j ∈ (poly w).support, ‖τ ((poly w).coeff j)‖) ≤ H) ∧
    jointEnvelope (K := F) (fun z => ∃ w j, (poly w).coeff j = z) (2*H) ∧
    (∀ (τ : F →+* ℂ) w j, ‖τ ((poly w).coeff j)‖ ≤ Real.exp (2*H)) ∧
    (∀ (v : FinitePlace F) w j, v ((poly w).coeff j) ≤ (v ((2:F)^bits))⁻¹) ∧
    (∀ w y, y ∉ bad → ∀ j : Fin l → ℕ, (∑ i, j i) < jetOrder m →
      ‖ρ₀.val (u10FixedRowVals E C bix e D Q₀ label poly w y j) - mixedMode e M w y j‖ ≤
        (2:ℝ)^(-((m:ℝ)*r^target))) ∧
    ∀ ρ : ↥reps, periodRow ρ ∧ ∃ (gal : F ≃ₐ[K] F) (κ : (ZMod N)ˣ),
      ρ.val = orbitEmbedding ρ₀.val gal ∧
      (∀ δ : F ≃ₐ[K] F, ρ.val = orbitEmbedding ρ₀.val δ → δ = gal) ∧
      ρ.val ζ = ZMod.stdAddChar κ.val ∧
      (∀ j x y (z : ℤ), ρ.val ((χ j x y : F)^z) =
        ZMod.stdAddChar (κ.val * dotProduct x.toAdd y.toAdd)^z) ∧
      (∀ w C₀, towerCutExponent s d b + 41 ≤ C₀ →
        RawOrbit e label hi ho Q₀ hf (jetOrder m) m len ⌊r⌋₊ gal ρ.val.toRingHom M
          (u10FixedRowVals E C bix e D Q₀ label poly w) ((2:ℝ)^(-(P*r^(2:ℝ)))) ((2:ℝ)^(P*r^C₀))) ∧
      U10FixedRowRelabel e S ρ.val.toRingHom κ χ
        (reindexUnit e (globalLetter label hi ho Q₀ hf gal)) (fullGridPerm label hi ho Q₀ hf gal)

/-- U10 bridge at UniformPhysicalCosts:103–126. Substitute the original layer
and period rows for L,Q,a,rows,rel,complete and its chart estimate for hr.
The restriction of the fixed embedding
selects the polynomial family. Its height bounds feed the costs call and
its orbit estimates feed the run call. The parent still needs he, hsample
and LocalModel. -/
theorem u10FixedRowOrbitPolynomial {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) {n : ℕ}
    (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ] (L : IntermediateField K Ω)
    [FiniteDimensional K L] [IsGalois K L]
    (R : E.points) (per : Periods E R n)
    (m k p l : ℕ) [NeZero (m^(k+1))] (hp : ¬ p ∣ m^(k+1))
    (β : Type) [Fintype β] (σ₀ : L →ₐ[ℚ] ℂ) (imag : K)
    (hbase : ∀ z : K, σ₀ (algebraMap K L z) = algebraMap K ℂ z)
    (him : σ₀ (algebraMap K L imag) = Complex.I)
    (chars : SameLevelCharacters (m^(k+1)) (k+1) l β σ₀.toRingHom)
    (reps : Finset (L →ₐ[ℚ] ℂ))
    (complete : ∀ ρ, ρ ∈ reps ↔ ∃ τ : L →ₐ[K] ℂ, τ.restrictScalars ℚ = ρ)
    (Q : ↥reps → fieldRows E.total L)
    (a : ↥reps → (Fin n → ZMod (m^(k+1))) →+ fieldRows E.total L)
    (rows : ∀ ρ : ↥reps, U10PeriodRow E Ω R per (m^(k+1)) L ρ.val (Q ρ) (a ρ))
    (rel : ∀ ρ τ : ↥reps, GridRelabel (Q ρ) (Q τ) (a ρ) (a τ))
    {dim : ℕ} {chartIdx : Type} [Fintype chartIdx] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base chartIdx)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (bix : Fin dim ≃ Fin n ⊕ Empty) (e : Fin l ≃ Letter (Fin n ⊕ Empty))
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (target : ℝ) (s d : ℕ) (α : {x : ℝ // 0 ≤ x}) (b aux : ℕ)
    (S : AddSubgroup ((Fin (k+1) → Fin l) → ZMod (m^(k+1))))
    (hr : uniformRowsAt (L := Ω) E C per.e per.exp t bix e per.u 0 D
      target s (k+1) d α b m aux) :
    letI := Q484.Upper.towerNumberField K L
    let N := m^(k+1)
    let G := Multiplicative (Fin l → ZMod N)
    let v := Sum.elim (t per.u) (0 : Empty → ℂ)
    let Ψ := LinearMap.toMatrix' (per.e.trans t).symm.toLinearMap
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix v).submatrix e e)ᵀ
    let im := algebraMap K L imag
    ¬ p ∣ N ∧ ∃ ρ₀ : ↥reps,
      (∀ z : L, ρ₀.val z = algebraMap Ω ℂ (z : Ω)) ∧ ρ₀.val im = Complex.I ∧
      ∃ (ζ₀ ζ : L) (χ₀ χ : Fin (k+1) × β → G → G →* Lˣ) (κ₀ : (ZMod N)ˣ),
        σ₀ ζ₀ = ZMod.stdAddChar (1 : ZMod N) ∧ ζ₀ ^ N = 1 ∧
        ρ₀.val ζ = ZMod.stdAddChar (1 : ZMod N) ∧ ζ ^ N = 1 ∧
        ρ₀.val ζ₀ = ZMod.stdAddChar κ₀.val ∧ ζ ^ κ₀.val.val = ζ₀ ∧
        (∀ j x y, (χ₀ j x y : L) = ζ₀ ^ (dotProduct x.toAdd y.toAdd).val) ∧
        (∀ j x y, (χ j x y : L) = ζ ^ (dotProduct x.toAdd y.toAdd).val) ∧
        (∀ j x y, (χ₀ j x y : L) = (χ j x y : L) ^ κ₀.val.val) ∧
        (∀ j, Function.Injective (χ j)) ∧ (∀ j x y, χ j (x*y) = χ j x * χ j y) ∧
        N • ((Q ρ₀,0) : vectorPoints E Empty L) = vectorMarked E Empty (R,0) ∧
        U10FixedRowData (F := ↥L) (N := N) (m := m) E C bix e D (Q ρ₀,0) (u10VectorLabel E (a ρ₀))
          M target s d b (precision α.val m aux) reps
          (fun ρ => U10VectorPeriodRow E Ω R per N L ρ.val (Q ρ) (a ρ)) ρ₀ im ζ χ S := by
  letI := Q484.Upper.towerNumberField K L
  intro N G v Ψ M im
  obtain ⟨hnp,ρ₀,restriction,_,hiI,w,hw,root,marked,hdiv,hlab,inj,onto,fix⟩ :=
    u10FixedComplexPeriodRow E Ω L R per m k p l hp β σ₀ imag hbase him chars reps
      complete Q a rows rel
  obtain ⟨ψ,hψ,mul,value⟩ := divisionCharacter l ρ₀.val.toRingHom w hw root
  have fixedChars : SameLevelCharacters N (k+1) l β ρ₀.val.toRingHom :=
    ⟨w,hw,root,fun _ => ψ,divisionQ_bijective,fun _ => hψ,divisionQ_mul,
      fun _ => mul,fun _ => value⟩
  obtain ⟨ζ,χ,hζ,hN,_,hχ,_,hmul,hval,_,grid⟩ :=
    u10OrbitFrequencyTransport E Ω R per N L (k+1) l β ρ₀.val fixedChars reps
      ρ₀.property e Q a rows rel complete S
  obtain ⟨ζ₀,hζ₀,root₀,χ₀,_,_,_,_,val₀⟩ := chars
  obtain ⟨κ₀,hκ₀,back,changeChar⟩ :=
    u10CompareRootFamilies σ₀.toRingHom ρ₀.val.toRingHom ζ₀ ζ hζ₀ root₀ hζ χ₀ χ val₀ hval
  refine ⟨hnp,ρ₀,restriction,hiI,ζ₀,ζ,χ₀,χ,κ₀,hζ₀,root₀,hζ,hN,hκ₀,back,val₀,hval,
    changeChar,hχ,hmul,marked,?_⟩
  let Q₀ : vectorPoints E Empty L := (Q ρ₀,0)
  let label := u10VectorLabel E (a ρ₀)
  letI := vectorAction E Empty L
  obtain ⟨_,hi,ho,hf,transport⟩ := grid
  obtain ⟨_,_,_,_,_,_,_,families⟩ := hr
  obtain ⟨bits,bad,hbits,hbad,choosePoly⟩ := families
  obtain ⟨keep,poly,hpoly⟩ :=
    choosePoly (F := ↥L) ρ₀.val restriction im hiI label hlab Q₀ inj onto fix hdiv
  obtain ⟨hd,hjoint,harch,hfin⟩ := dyadicTowerHeight poly bits im (dyadicTowerI ρ₀.val hiI)
    hbits (fun w => (hpoly w).1) (fun w => (hpoly w).2.1) (fun w => (hpoly w).2.2.1)
  refine ⟨hi,ho,hf,bits,bad,poly,hbits,hbad,keep,hd,fun w => (hpoly w).2.1,
    fun w => (hpoly w).2.2.1,hjoint,harch,hfin,fun w => (hpoly w).2.2.2.1,?_⟩
  intro ρ
  obtain ⟨periodRow,gal,κ,hgal,unique,hκ,powers,move,relabel,freq⟩ := transport ρ
  refine ⟨periodRow,gal,κ,hgal,unique,hκ,powers,?_,?_⟩
  · intro w C₀ hc
    rw [hgal]
    exact (hpoly w).2.2.2.2 C₀ hc gal
  · refine ⟨move,relabel,?_⟩
    intro j
    obtain ⟨bij,_,law,_⟩ := freq j
    exact ⟨bij,law⟩

#print axioms u10FixedRowOrbitPolynomial
end
end Q484.OneEquation
