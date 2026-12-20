import Q484.QuantFull.LayerArithmetic
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.OneEquation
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

open Q484.MovingCompare Q484.Stopping NumberField IsDedekindDomain
open scoped NumberField
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

open Q484.General
open scoped Fin.CommRing
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 20000000

open Q484.Signed Q484.Criterion Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Corners Q484.Compression
open Q484.AddChange Topology
set_option maxHeartbeats 60000000
set_option maxRecDepth 30000
private theorem receiveFiniteFreq (d m : ℕ) : Finite (BoundedFrequency d m) := by
  let f : BoundedFrequency d m → Fin d → Fin (2*m+1) :=
    fun x i => ⟨(x.val i + (m:ℤ)).toNat, by have := x.property i; omega⟩
  apply Finite.of_injective f
  intro x y he
  apply Subtype.ext
  funext i
  have hx := x.property i
  have hy := y.property i
  have he' : (x.val i + (m:ℤ)).toNat = (y.val i + (m:ℤ)).toNat :=
    congrArg Fin.val (congrFun he i)
  omega

theorem receiveLayerOfArithmetic {K L : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field L]
    [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n dim l : ℕ} {T ρ : Type} [Fintype T] [DecidableEq T] [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) (u : T → ℂ)
    (D₁ : letI := (sectionConstants C).toAlgebra
      Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
    (R : E.points × Additive (T → Kˣ)) (k d c w : ℕ)
    {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] {p : ℕ}
    [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    [Algebra K Cp] [IsScalarTower ℚ K Cp] [CharZero L]
    [Nonempty (Fin n ⊕ T)]
    (x : Fin n → Cp) (y : T → Cp)
    (mem : ∀ i, Sum.elim x y i ∈ closure (Set.range (IsScalarTower.toAlgHom ℚ K Cp)))
    {ep : (Fin n → Cp) → E.ambientPoints Cp}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {H δ : ℝ} {Cbad : ℕ}
    (recv : MarkedReceivers (Ω:=L) E p R ep x y good C H δ Cbad mem)
    (hD : SectionDirectionsL (E := E) C params good (fun i => ⇑(D₁ i)))
    (P : Fin n → ρ → MvPolynomial ρ K)
    (hP : letI := (sectionConstants C).toAlgebra
      ∀ i a, aeval C.coord (P i a) = D₁ i (C.coord a))
    (onto : Function.Surjective (exp.comp e.toLinearMap.toAddMonoidHom))
    (ker : ∀ z, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (hk : 2 ≤ k+1) (hw : 1 ≤ w) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (s cost b₀ : ℕ) (target C₂ accuracy : ℝ)
    (hcost : towerLargeExponent d w+130 ≤ cost) (hb₀ : towerLargeExponent d w+131 ≤ b₀)
    (h₂ : 2 ≤ C₂) {m aux : ℕ → ℕ} (hs : PaperScale m aux) :
    let σ := IsScalarTower.toAlgHom ℚ K Cp
    let point₀ := Sum.elim x y
    let α : {x : ℝ // 0 ≤ x} := ⟨exponent l (k+1), by unfold exponent; positivity⟩
    let z := max (10 * ((2*(k+1+65):ℕ):ℝ)) ((cost:ℝ)+3)
    let E₁ := 2*(2*(z+1)+1)
    ∀ᶠ r in atTop, ∀ bs br : ℕ,
      uniformRowsAt (L := L) E C e exp t bix ιe mark u (fun i => ⇑(D₁ i))
        target k (k+1) d α bs (m r) (aux r) →
      receiveRowsAt (L := L) E C e exp t bix ιe (fun i => ⇑(D₁ i)) (k+1) (k+1) d α.val
        (nodeAccuracy E₁ accuracy) ((b₀:ℝ)+2) 0 br (m r) (aux r) →
      layerArithmetic (L := L) (p := p) E C e exp t bix ιe mark u D₁ R k d c w
        σ point₀ mem s b₀ (m r) (aux r) →
      ReceiveLayer (L := L) (p := p) E C e exp t bix ιe mark u D₁ R k d c w
        σ point₀ mem cost target C₂ (nodeK l c s 1) (nodeC d (k+1) br E₁ accuracy)
        b₀ ((b₀:ℝ)+2) accuracy (m r) (aux r) := by
  intro σ point₀ α z E₁
  let ef := (k+1)*(Fintype.card (Fin n) ^ 2 + Fintype.card (Fin n) + 1 + Fintype.card T + 1)+1
  have hl : 0 < l := Fin.pos (ιe.symm (.inl ()))
  have hα : 0 < exponent l (k+1) := by unfold exponent; positivity
  have top := smooth_top.comp hs.m_top
  have ready := marked_grid_ready recv hs hα hk hd hd1 d
  unfold MarkedGridReady at ready
  filter_upwards [ready, eventualTrueRow E C bix ιe D₁ P hP R d ef w c hw hs,
    receiveCounts hs hk ((Fintype.card (Fin n ⊕ T) + 1) * (2*Cbad)), receiveNonempty hs,
    top.eventually (eventually_ge_atTop (2^40)),top.eventually (eventually_ge_atTop (2*(c:ℝ)))]
    with r grid tru count ne hr hc
  intro bs br src nodes ar
  unfold ReceiveLayer
  intro expE u₀ v Ψ U v₀ maxpl hov z' E₁' τ Γ N ef' nz hpN F nf fin normal Q hQ hdiv
  letI := vectorAction E T F
  intro label
    hl hi ho hf incl iso baseEq hdis σ₀ hσ₀ im him root hroot' hroot
  unfold layerArithmetic at ar
  obtain ⟨tower,poly⟩ := ar hpN F Q hQ hdiv label hl hi ho hf incl iso baseEq hdis σ₀ hσ₀ im him root hroot' hroot
  refine ⟨tower,?_⟩
  have hC : 2*(c:ℝ) ≤ (C₂-1)*smoothR (m r) :=
    le_trans hc (le_mul_of_one_le_left (smoothR_pos _).le (by linarith))
  obtain ⟨hwgt,hχ⟩ := receiveWeights ιe (m r)
  refine uniformQualitativeRows E C e exp t bix ιe mark u (fun i => ⇑(D₁ i))
    target k (k+1) d α bs (m r) (aux r) src p br c s E₁ accuracy b₀ ((b₀:ℝ)+2) cost C₂ nodes
    σ₀ hσ₀ im him label hl Q hi ho hf hdiv v₀ (fun w i => incl w (Γ i))
    root hroot hroot' hpN hr hC hwgt hχ ?_
  intro bits q hbits hdeg hsize hfloor hjoint harch hfin
  obtain ⟨hj,_,hdegree,hBr,hB,run⟩ := grid
  let τ₀ : F →ₐ[K] ℂ := (IsScalarTower.toAlgHom K L ℂ).comp F.val
  obtain ⟨herr,_,hPoly,_,_,_,_,_,_,_,_,_,shift,except,_,hcount,_,hrw,hrad,hrad1,hpow,hpv,hu,hζ,hy,ha⟩ :=
    run hpN F expE onto ker Q hQ label hl hi ho hD τ₀ bix ιe incl iso baseEq
      id q bits hbits (fun v u a => receiveFiniteDyadic p v₀ v (fun z => hfin z u a)) hdeg
  unfold receivePolyAt at poly
  letI : Finite (BoundedFrequency l (m r)) := receiveFiniteFreq l (m r)
  letI : Fintype (BoundedFrequency l (m r)) := Fintype.ofFinite _
  have htrue := tru p v₀ k cost b₀ hcost hb₀ label Q hQ hdis tower bits q hbits hfloor hjoint harch hfin
  have hpoly := poly bits q hbits hdeg hsize hfloor hjoint harch hfin
  have hb : 1 ≤ (b₀:ℝ) := by exact_mod_cast (show 1 ≤ b₀ by omega)
  have hb' : ((b₀-1:ℕ):ℝ) = (b₀:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  refine ⟨?_,?_,shift,except,_,_,hj,hB,hBr,hdegree b₀ hb,herr,hPoly,?_,hrw,hrad,hrad1,hpow,hpv,hu,hζ,hy,ha⟩
  · simpa only [← hb', Real.rpow_natCast] using htrue
  · simpa only [← hb', Real.rpow_natCast] using hpoly
  · intro v
    exact count _ _ (by simpa only [Nat.card_eq_fintype_card] using hcount v)

#print axioms receiveLayerOfArithmetic
end Q484.OneEquation
