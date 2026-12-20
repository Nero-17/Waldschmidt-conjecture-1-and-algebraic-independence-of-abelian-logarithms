import Q484.QuantFull.UniformRowPolynomial
import Q484.QuantFull.ReceiveNodeWindow
import Q484.QuantFull.SimpleAlphaRows
import Q484.ReceiveOrbit.UniformNode
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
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

open Q484.General Q484.Criterion Q484.TraceNext Q484.OnePlaceFull Q484.Upper
set_option maxHeartbeats 50000000
set_option maxRecDepth 30000
def uniformAlphaStatement {K L : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field L]
    [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n dim l : ℕ} {T ρ : Type} [Fintype T] [DecidableEq T] [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) (u : T → ℂ)
    (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
    (target : ℝ) (k power d : ℕ) (α : {x : ℝ // 0 ≤ x}) (b m aux : ℕ) [Nonempty (Fin n ⊕ T)] [NeZero (m^power)]
    (hr : uniformRowsAt (L := L) E C e exp t bix ιe mark u D target k power d α b m aux)

    (p b₂ c s : ℕ) [Fact p.Prime] (Cmin E₁ accuracy b₀ cGrid cost C₂ : ℝ)
    (hnodes : receiveRowsAt (L:=L) E C e exp t bix ιe D power power d α.val
      (nodeAccuracy E₁ accuracy) cGrid Cmin b₂ m aux)
    [Nonempty (Fin ⌈X m^3⌉₊)] : Prop :=
    let σ := Unit ⊕ (Option (Fin dim) × ρ)
    let v := Sum.elim (t mark) u
    let Ψ := LinearMap.toMatrix' (e.trans t).symm.toLinearMap
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix v).submatrix ιe ιe)ᵀ
    let R := smoothR m
    let N := m ^ power
    ∀ {F : Type}
      [Field F] [NumberField F] [Algebra K F] [Algebra F L] [IsScalarTower K F L] [Normal K F] [FiniteDimensional K F]
      (σ₀ : F →ₐ[ℚ] ℂ) (hσ₀ : ∀ x, σ₀ x = algebraMap L ℂ (algebraMap F L x))
      (im : F) (him : σ₀ im = Complex.I)
      (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
      (hlab : ∀ a, vectorEmbedding E T (towerPoints K L ℂ E.total)
        (algebraMap L ℂ) (vectorTower E T F L (label a)) =
        periodValue (complexProductExp (exp.comp e.toLinearMap.toAddMonoidHom)) N a)
      (Q : vectorPoints E T F)
      (hinj : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ a, label a = y)
      (hf : ∀ g : F ≃ₐ[K] F, vectorAct E T g (N • Q) = N • Q)
      (hdiv : vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
        (vectorTower E T F L Q) = complexProductExp (exp.comp e.toLinearMap.toAddMonoidHom)
          ((N : ℂ)⁻¹ • Sum.elim (e.symm mark) (complexTorusFrame.symm u))),
    let H := (m:ℝ)*R^(d+3)
    ∀ (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
      (point : ∀ v, Fin n ⊕ T → receiveField F p place v)
      (root : F) (_ : root ^ N = 1) (_ : σ₀ root = ZMod.stdAddChar (1 : ZMod N))
      (_ : ¬p ∣ N) (_ : 2^40 ≤ R) (_ : 2*(c:ℝ) ≤ (C₂-1)*R),
    let scale := precision α.val m aux
    let J := jetOrder m
    let cut := ⌈42 * scale⌉₊
    let places := primesOverFinset place (𝓞 F)
    let Kv := fun v : ↥places => receiveField F p place v
    let embed := fun v => algebraMap F (Kv v)
    let limit := scale*R^(b₀-1)
    let χ := fun u : BoundedFrequency l m => sourceTorusFreq ιe u
    let weights := fun u => gridWeight ιe (χ u)
    let A₁ := (Fintype.card T:ℝ)*m
    (∀ u i, |(weights u i : ℝ)| ≤ A₁) →
    (∀ u, (∑ i, |(χ u i : ℝ)|) ≤ A₁) →
    (∀ (bits : ℕ) (q : BoundedFrequency l m → MvPolynomial σ F),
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
    let ev := fun v => (MvPolynomial.eval (point v)).comp (MvPolynomial.map (embed v))
    jetRowCosts p place J (fun u y j (_ : Unit) => Q484.Mixed.jetConvolution (a u y) (b u y) j)
      R c ((m:ℝ)*R^cost*Real.log 2) (min limit ((m:ℝ)*R^cost)) ((m:ℝ)*R^cost) ∧
    jetRowCosts p place J (fun u y j d => (Q484.Mixed.jetConvolution (P u y) (Z u y) j).coeff d)
      R s limit limit limit ∧
    ∃ (shift : Ideal (𝓞 F) → Fin n ⊕ T → ZMod N) (except : ↥places → Finset Y) (bound ε : ℝ),
    J ≤ cut ∧ 1 ≤ (p:ℝ) ∧ 1 ≤ (p:ℝ)*(p:ℝ)⁻¹ ∧
    2*(cut+J)+cut+(cut+J*1) ≤ ⌊scale*R^b₀⌋₊ ∧
    max (ε*(p:ℝ)^J) (bound*((1/2:ℝ)^(cut+1)*(p:ℝ)^J)) ≤ (2:ℝ)^(-40*scale) ∧
    (∀ u y j, (∑ i, j i) ≤ J → (P u y j).totalDegree ≤ 2*(cut+J)+cut) ∧
    (∀ v, (except v).card * ⌊R⌋₊^40 ≤ Fintype.card Y) ∧
      (∀ x : Y, x.1.val ≤ N) ∧
      (0 < (p:ℝ)⁻¹) ∧ (p:ℝ)⁻¹ ≤ 1 ∧ ((p:ℝ)⁻¹)^(p-1) ≤ (p:ℝ)⁻¹ ∧
      (∀ t : ↥places, ‖(p : Kv t)‖ = (p:ℝ)⁻¹) ∧
      (∀ t : ↥places, ∀ i : T, ‖point t (.inr i)‖ ≤ (p:ℝ)⁻¹/2) ∧
      (∀ x i, (gridRoot label x i : F)^N = 1) ∧
      (∀ (t : ↥places) (x : Y) i, embed t (gridTorus label Q x i : F) =
        NormedSpace.exp ((((markAddEquiv (shift t.val) x).1.val : Kv t) / N) * point t (.inr i)) *
        embed t (gridRoot label (markAddEquiv (shift t.val) x) i : F)) ∧
      ∀ (v₀ : ↥places) u x, x ∉ except v₀ → ∀ j, (∑ i, j i) ≤ J →
       ‖embed v₀ (a u x j) - ev v₀ (P u (markAddEquiv (shift v₀.val) x) j)‖ ≤ ε ∧
       ‖ev v₀ (P u (markAddEquiv (shift v₀.val) x) j)‖ ≤ bound) →
    alphaRows K m aux power l p ιe α.val E₁ (nodeK l c s 1) (max Cmin (receiveExponent d power b₂ (nodeAccuracy E₁ accuracy) + 45)) accuracy
      b₀ cGrid cost target C₂ F place point ω (ω • period Ψ ω⁻¹) v σ₀

theorem uniformAlphaRows {K L : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field L]
    [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n dim l : ℕ} {T ρ : Type} [Fintype T] [DecidableEq T] [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) (u : T → ℂ)
    (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
    (target : ℝ) (k power d : ℕ) (α : {x : ℝ // 0 ≤ x}) (b m aux : ℕ) [Nonempty (Fin n ⊕ T)] [NeZero (m^power)]
    (hr : uniformRowsAt (L := L) E C e exp t bix ιe mark u D target k power d α b m aux)

    (p b₂ c s : ℕ) [Fact p.Prime] (Cmin E₁ accuracy b₀ cGrid cost C₂ : ℝ)
    (hnodes : receiveRowsAt (L:=L) E C e exp t bix ιe D power power d α.val
      (nodeAccuracy E₁ accuracy) cGrid Cmin b₂ m aux)
    [Nonempty (Fin ⌈X m^3⌉₊)] :
    uniformAlphaStatement E C e exp t bix ιe mark u D target k power d α b m aux hr
      p b₂ c s Cmin E₁ accuracy b₀ cGrid cost C₂ hnodes := by
  unfold uniformAlphaStatement
  intro σ v Ψ M R N F fld nf alg algl st norm fin σ₀ hσ₀ im him label hlab Q hinj ho hf hdiv H
    place maxpl hov point root hroot hroot' hp hR hC scale J cut places Kv embed limit χ weights A₁ hw hχ data
  obtain ⟨bits,bad,q,hbad₀,hbits,hdeg,hsize,hd,hjoint,harch,hfin,hrow⟩ :=
    uniformRowPolynomial E C e exp t bix ιe mark u D target k power d α b m aux hr
      σ₀ hσ₀ im him label hlab Q hinj ho hf hdiv
  obtain ⟨trueRow,polyRow,shift,except,bound,ε,hc,hB,hBr,hD,herr,hP,hbad,hrw,hr,hr1,hrad,_,hu,hζ,hy,ha⟩ :=
    data bits q hbits hdeg hsize hd hjoint harch hfin
  have auxWindow := hnodes
  unfold receiveRowsAt at auxWindow
  obtain ⟨hl,hs,hn,hm,hside,_⟩ := auxWindow
  have node := receiveRowsAt.node E C e exp t bix ιe D power power d α.val
    (nodeAccuracy E₁ accuracy) cGrid Cmin b₂ m aux hnodes (β:=Fin ⌈X m^3⌉₊) label hlab hinj ho q hdeg hsize places shift
  have ready := simpleAlphaRows K m aux power l p ιe α.val E₁ (nodeK l c s 1)
    (max Cmin (receiveExponent d power b₂ (nodeAccuracy E₁ accuracy) + 45)) accuracy b₀ cGrid cost target C₂ F place point ω
    (ω • period Ψ ω⁻¹) v σ₀ root hroot hroot'
  unfold simpleAlphaStatement at ready
  have hlim : 0 ≤ limit := by
    have hs' : 0 ≤ R := zero_le_one.trans hs
    unfold limit scale precision
    positivity
  exact ready (fun v => (markAddEquiv (shift v)).toEquiv) _ _ cut hp _ hr hr1 hrad hu
    (fun y => y.1.val) (gridRoot label) (gridTorus label Q) hζ hy χ (ιe.symm (.inl ())) weights
    (fun v _ => except v) _ limit limit bound p ε A₁ hBr hw hc hB hrw hχ hD herr hP
    (fun v _ => hbad v) hlim le_rfl le_rfl ha bad c s hR hbad₀ hC hrow trueRow polyRow
    _ (2*l+2) (nodeRank c s 1) hl hs hn le_rfl (Nat.le_ceil _) hside hm le_rfl node

#print axioms uniformAlphaRows
end Q484.QuantTheta
