import Q484.HeightFull.ChosenGridAlpha
import Q484.HeightFull.ChosenLayerConstants
import Q484.QuantFull.LayerArithmeticAlpha
import Q484.QuantFull.UniformAlphaRows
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
open Q484.Tensor Q484.Crystal
def ChosenPricedLayer {K L : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field L]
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
    (σ : K →ₐ[ℚ] Cp) (point₀ : Fin n ⊕ T → Cp) (mem : ∀ i, point₀ i ∈ closure (Set.range σ))
    (α cost b₀ : ℝ) (s m aux : ℕ) : Prop :=
    let expE := exp.comp e.toLinearMap.toAddMonoidHom
    let u₀ := Sum.elim (e.symm mark) (complexTorusFrame.symm u)
    let v := Sum.elim (t mark) u
    let Ψ := LinearMap.toMatrix' (e.trans t).symm.toLinearMap
    let U := ω • period (T := T) Ψ ω⁻¹
    let v₀ := markedPlace σ.toRingHom
    ∀ [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})],
    let τ := groundMap p σ
    let Γ := fun i => (⟨point₀ i,mem i⟩ : cmBaseClosure p σ)
    let N := m^k
    let ef := k*(Fintype.card (Fin n) ^ 2 + Fintype.card (Fin n) + 1 + Fintype.card T + 1)+1
    ∀ [NeZero N], ¬ p ∣ N →
    ∀ (F : IntermediateField K L) [NumberField F] [FiniteDimensional K F] [Normal K F]
      (Q : vectorPoints E T F),
    N • Q = vectorMarked E T R →
    vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
      (vectorTower E T F L Q) = complexProductExp expE ((N : ℂ)⁻¹ • u₀) →
    letI := vectorAction E T F
    ∀ (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F),
      (∀ w, vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
        (vectorTower E T F L (label w)) = periodValue (complexProductExp expE) N w) →
    ∀ (hi : Function.Injective label)
      (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
      (hf : ∀ g : F ≃ₐ[K] F, vectorAct E T g (N • Q) = N • Q)
      (incl : ∀ v, ↥(cmBaseClosure p σ) →+* receiveField F p v₀ v),
      (∀ v, Isometry (incl v)) → (∀ v a, incl v (τ a) =
        algebraMap F (receiveField F p v₀ v) (algebraMap K F a)) →
      (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ (m:ℝ)^ef →
    ∀ (σ₀ : F →ₐ[ℚ] ℂ), (∀ x : F, σ₀ x = algebraMap L ℂ (x : L)) →
    ∀ im : F, σ₀ im = Complex.I → ∀ ζ : F, σ₀ ζ = ZMod.stdAddChar (1 : ZMod N) →
      ζ ^ N = 1 →
      towerArithmetic C bix ιe (fun i => ⇑(D₁ i)) p v₀ m d c w label Q ∧
    ∀ {I₀ J₀ : Type} [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    (left right : J₀ → I₀) (factor : ℕ) (idx : Fin n ⊕ T → Option (MarkIndex I₀ J₀))
    (x₀ : MarkParam I₀ J₀ → ↥(cmBaseClosure p σ)), Γ = chartArgument left right factor x₀ ∘ idx →
    complexBallApproximation F →
    let D := fun i => ⇑(D₁ i)
    let R := smoothR m
    let scale := precision α m aux
    let J := jetOrder m
    let cut := ⌈42 * scale⌉₊
    let limit := scale*R^(b₀-1)
    let χ := fun u : BoundedFrequency l m => sourceTorusFreq ιe u
    let weights := fun u => gridWeight ιe (χ u)
    let H := (m:ℝ)*R^(d+3)
    ∀ (bits : ℕ) (q : BoundedFrequency l m → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F),
      (bits:ℝ) ≤ H →
      (∀ u, ((q u).totalDegree:ℝ) ≤ H) →
      (∀ u (τ : F →+* ℂ), Real.log (1 + ∑ a ∈ (q u).support, ‖τ ((q u).coeff a)‖) ≤ H) →
      (∀ w, (q w).totalDegree ≤ ⌊H⌋₊) →
      jointEnvelope (K := F) (fun z => ∃ w a, (q w).coeff a = z) (2*H) →
      (∀ (τ : F →+* ℂ) w a, ‖τ ((q w).coeff a)‖ ≤ Real.exp (2*H)) →
      (∀ (v : FinitePlace F) w a, v ((q w).coeff a) ≤ (v ((2:F)^bits))⁻¹) →
    let Y := FullGrid (Fin n ⊕ T) N
    let h := mixedDirectionIndex bix ιe
    let P₀ := fun u y (j : Fin l → ℕ) => mixedGridPolynomial bix h C D label y cut (max J (∑ i, j i)) (q (u : BoundedFrequency l m)) j
    let a₀ := fun u (x : FullGrid (Fin n ⊕ T) N) => letterCoeff (q (u : BoundedFrequency l m))
      (mixedCoordinates bix h C D ((x.1.val:F)/N) (fun i => (gridBlock Q label x (i.map bix)).1))
    let t := fun (u : BoundedFrequency l m) y => torusJet (pureColumnValue bix label y) (pureColumnFreq bix ιe u)
      (fun i => (pureColumnWeight bix ιe u i : F))
    let a := fun u y => Q484.Mixed.jetConvolution (a₀ u y) (t u y)
    let P := fun u y => Q484.Mixed.jetConvolution (P₀ u y) (fun j => MvPolynomial.C (t u y j))
    let t₀ := ιe.symm (.inl ())
    let W₁ := fun u => markedWeight (Fin n) (χ u) t₀ (fun i => (weights u i : F))
    let b := fun u y => torusJet (gridTorus label Q y) (χ u) (fun i => (weights u i : F))
    let Z := fun u (y : Y) j => correctedTorusJet (Fin n) y.1.val N (gridRoot label y) (χ u) t₀ (W₁ u) cut j
    ∃ (shift : Ideal (𝓞 F) → Fin n ⊕ T → ZMod N) (except : ↥(primesOverFinset v₀ (𝓞 F)) → Finset Y),
    (∀ u y j, (∑ i, j i) ≤ J → (P u y j).totalDegree ≤ 2*(cut+J)+cut) ∧
    (∀ v, (except v).card * ⌊R⌋₊^40 ≤ Fintype.card Y) ∧
    let recvHeight := (m:ℝ)*R^(max (d+3) 41+2)
    let M := max (min limit ((m:ℝ)*R^cost)) (recvHeight + R^192)
    let deleted := Fintype.card (JetIndex l J) * (Fintype.card Y / ⌊R⌋₊^40)
    ChosenAlphaResult J (receiveField F p v₀) (fun v => algebraMap F (receiveField F p v₀ v)) left right factor idx (fun v => incl v ∘ x₀) (fun v => (markAddEquiv (shift v.val)).toEquiv)
      (fun u y => Q484.Mixed.jetConvolution (P u y) (Z u y))
      (fun u y => Q484.Mixed.jetConvolution (a u y) (b u y)) p c s deleted (fun v _ => except v)
      R ((m:ℝ)*R^cost*Real.log 2) ((m:ℝ)*R^cost) limit limit M scale

private theorem pricedFiniteFreq (d m : ℕ) : Finite (BoundedFrequency d m) := by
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

set_option maxHeartbeats 415000
theorem chosenPricedLayerOfArithmetic {K L : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field L]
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
    (hk : 2 ≤ k) (hw : 1 ≤ w) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (α : {x : ℝ // 0 ≤ x}) (hα : 0 < α.val)
    (s cost b₀ : ℕ)
    (hcost : towerLargeExponent d w+130 ≤ cost) (hb₀ : towerLargeExponent d w+131 ≤ b₀)
    {m aux : ℕ → ℕ} (hs : PaperScale m aux) :
    let σ := IsScalarTower.toAlgHom ℚ K Cp
    let point₀ := Sum.elim x y
    ∀ᶠ r in atTop,
      layerArithmeticAlpha (L := L) (p := p) E C e exp t bix ιe mark u D₁ R k d c w
        σ point₀ mem s b₀ α.val (m r) (aux r) →
      ChosenPricedLayer (L := L) (p := p) E C e exp t bix ιe mark u D₁ R k d c w
        σ point₀ mem α.val cost b₀ s (m r) (aux r) := by
  intro σ point₀
  let ef := k*(Fintype.card (Fin n) ^ 2 + Fintype.card (Fin n) + 1 + Fintype.card T + 1)+1
  have top := smooth_top.comp hs.m_top
  have ready := marked_grid_ready recv hs hα hk hd hd1 d
  unfold MarkedGridReady at ready
  filter_upwards [ready, alphaTrueRow E C bix ιe D₁ P hP R d ef w c hw hs,
    receiveCounts hs hk ((Fintype.card (Fin n ⊕ T) + 1) * (2*Cbad)), receiveNonempty hs,
    chosen_constants_eventually hs.m_top H δ p s]
    with r grid tru count ne hconst
  obtain ⟨hm,hr,hH,hδ,hp',hs'⟩ := hconst
  intro ar
  unfold ChosenPricedLayer
  intro expE u₀ v Ψ U v₀ maxpl hov τ Γ N ef' nz hpN F nf fin normal Q hQ hdiv
  letI := vectorAction E T F
  intro label
    hl hi ho hf incl iso baseEq hdis σ₀ hσ₀ im him root hroot' hroot
  unfold layerArithmeticAlpha at ar
  obtain ⟨tower,poly⟩ := ar hpN F Q hQ hdiv label hl hi ho hf incl iso baseEq hdis σ₀ hσ₀ im him root hroot' hroot
  refine ⟨tower,?_⟩
  intro I₀ J₀ fi di fj dj fc dc left right factor idx x₀ hΓ fw D radius scale J cut limit χ weights size
  intro bits q hbits hdeg hsize hfloor hjoint harch hfin
  obtain ⟨hj,_,hdegree,hBr,hB,run⟩ := grid
  let τ₀ : F →ₐ[K] ℂ := (IsScalarTower.toAlgHom K L ℂ).comp F.val
  obtain ⟨herr,_,hPoly,_,_,_,_,_,_,_,_,_,shift,except,_,hcount,_,hrw,hrad,hrad1,hpow,hpv,hu,hζ,hy,ha⟩ :=
    run hpN F expE onto ker Q hQ label hl hi ho hD τ₀ bix ιe incl iso baseEq
      id q bits hbits (fun v u a => receiveFiniteDyadic p v₀ v (fun z => hfin z u a)) hdeg
  unfold receivePolyAlpha at poly
  letI : Finite (BoundedFrequency l (m r)) := pricedFiniteFreq l (m r)
  letI : Fintype (BoundedFrequency l (m r)) := Fintype.ofFinite _
  have htrue := tru p v₀ α.val hα.le cost b₀ hcost hb₀ label Q hQ hdis tower bits q hbits hfloor hjoint harch hfin
  have hpoly := poly bits q hbits hdeg hsize hfloor hjoint harch hfin
  have hb : 1 ≤ (b₀:ℝ) := by exact_mod_cast (show 1 ≤ b₀ by omega)
  have hb' : ((b₀-1:ℕ):ℝ) = (b₀:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hbad : ∀ v, (except v).card * ⌊smoothR (m r)⌋₊^40 ≤ Fintype.card (FullGrid (Fin n ⊕ T) N) :=
    fun v => count _ _ (by simpa only [Nat.card_eq_fintype_card] using hcount v)
  refine ⟨shift,except,hPoly,hbad,?_⟩
  letI : Nonempty (JetIndex l (jetOrder (m r))) := ⟨⟨fun _ => 0, by simpa [Q484.Smooth.jetDegree,jetOrder] using (Nat.ceil_pos.mpr (mul_pos (show 0 < (m r:ℝ) by exact_mod_cast hm) (pow_pos (smoothR_pos _) 40)))⟩⟩
  have hpt (v : ↥(primesOverFinset v₀ (𝓞 F))) :
      chartArgument left right factor (incl v ∘ x₀) ∘ idx = fun i => incl v (Γ i) := by
    funext i
    simp only [hΓ, Function.comp_apply, chartArgument_map]
  refine chosen_grid_alpha (F:=F) (K:=K) (E:=E) C bix ιe D N (m r) (aux r) p c s d (max (d+3) 41)
    α.val b₀ cost H δ hm hd (le_max_left _ _) (le_max_right _ _) label Q v₀ fw hpN left right factor idx
    (fun v => incl v ∘ x₀) hr hH hδ hp' hs' bits q hbits ?_ ?_ shift except _ hj hB hBr
    (hdegree b₀ hb) herr hPoly hbad hrw hrad hrad1 hpow hpv ?_ hζ ?_ ?_
  · simpa only [← hb', Real.rpow_natCast] using htrue
  · simpa only [← hb', Real.rpow_natCast] using hpoly
  · simpa only [hpt] using hu
  · simpa only [hpt] using hy
  · intro v₁ u₁ x₁ hx₁ j₁ hj₁
    rw [hpt v₁]
    exact ha v₁ u₁ x₁ hx₁ j₁ hj₁
#print axioms chosenPricedLayerOfArithmetic
end Q484.OneEquation
