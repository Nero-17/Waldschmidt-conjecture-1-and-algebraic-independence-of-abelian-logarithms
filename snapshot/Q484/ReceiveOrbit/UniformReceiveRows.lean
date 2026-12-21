import Q484.ReceiveOrbit.PureReceiveNodes
import Q484.ReceiveOrbit.ZeroChart
import Q484.ReceiveOrbit.ZeroChartOpen
import Q484.ReceiveOrbit.ReceiveWidth
import Q484.ReceiveOrbit.ReceiveDegree
import Q484.ReceiveOrbit.FieldBudget
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.ChartPhysical Q484.Division Q484.Local
open Q484.ChartFull
open Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

open Q484.ReceivingFull Q484.Main Q484.Mixed
open Q484.CompareFull Q484.QuantTheta
open Q484.Tubes Q484.FourierCut
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)

open Q484.General
def receiveExponent (d k b : ℕ) (T : ℝ) : ℝ :=
  (((d+6+7+2+6:ℕ):ℝ) + 1) + T + (k:ℝ) + 70 + ((b:ℝ)+1) + 1

def receiveRowsAt {K L : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field L]
    [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n dim l : ℕ} {T ρ : Type} [Fintype T] [DecidableEq T] [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
    (k power d : ℕ) (α T' cGrid Cmin : ℝ) (b m aux : ℕ) : Prop :=
    let R := smoothR m
    let N := m ^ power
    let J := jetOrder m
    let prec := precision α m aux
    let sz := ⌊prec * R^cGrid⌋₊+1
    let ℓ := ⌈prec * R ^ (receiveExponent d k b T')⌉₊
    let order := ⌈42 * prec⌉₊
    let C₀ := max Cmin (receiveExponent d k b T' + 45)
    let ε := (2:ℝ)^(-(prec * R^T'))
    let W := (2:ℝ)^(prec * R^C₀)
    0 < ℓ ∧ 1 ≤ R ∧ ℓ * ⌊R⌋₊^40 ≤ N ∧ ℓ ≤ m^2 ∧
    ((3 * (ℓ * ⌊R⌋₊ ^ 40) : ℕ) : ℝ) ≤ prec * R ^ C₀ ∧
    (order:ℝ) ≤ prec * R ∧ 0 < N ∧ ∀ [NeZero N],
    ∀ {F Ω : Type} [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L] [Normal K F]
      (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
      (hlab : ∀ a, vectorEmbedding E T (towerPoints K L ℂ E.total)
        (algebraMap L ℂ) (vectorTower E T F L (label a)) =
        periodValue (complexProductExp (exp.comp e.toLinearMap.toAddMonoidHom)) N a)
      (hinj : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ a, label a = y)
      (q : Ω → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
      (freq : Ω → BoundedFrequency l m)
      (hdeg : ∀ u, ((q u).totalDegree:ℝ) ≤ (m:ℝ)*R^(d+3))
      (hsize : ∀ u (τ : F →+* ℂ), Real.log (1 + ∑ a ∈ (q u).support, ‖τ ((q u).coeff a)‖) ≤ (m:ℝ)*R^(d+3)),
    let Ψ := LinearMap.toMatrix' (e.trans t).symm.toLinearMap
    let χ := fun u => sourceTorusFreq ιe (freq u)
    ∀ (shift : Fin n ⊕ T → ZMod N) (i : (Fin n ⊕ T) → Fin sz) (φ : F →ₐ[K] ℂ),
    let x := fun a => ((i a).val : ℤ)
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix (fun a => (x a : ℂ))).submatrix ιe ιe)ᵀ
    ∃ h : (Matrix (Fin l) (Fin l) (ZMod N))ˣ, ∀ u : Ω,
      AnalyticRow J m ℓ ⌊R⌋₊ φ.toRingHom (fun i => (x i : F)) h M (mixedOrder ιe N)
        (markAddEquiv shift).toEquiv
        (fun y => Q484.Mixed.jetConvolution
          (fun j => mixedGridPolynomial bix (mixedDirectionIndex bix ιe) C D label y order
            (max J (∑ i, j i)) (q u) j)
          (fun j => MvPolynomial.C (torusJet (pureColumnValue bix label y) (pureColumnFreq bix ιe (freq u))
            (fun i => (pureColumnWeight bix ιe (freq u) i : F)) j)))
        (fun y => y.1.val) (fun y => (label y.2.1).2.toMul)
        (χ u) (ιe.symm (.inl ())) (fun i => (gridWeight ιe (χ u) i : F)) order ε W

theorem uniformReceiveRows {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (Z : E.total.left.Opens) {ρ : Type} [Fintype ρ] (X : ρ → Γ(E.total.left,Z))
    (present : SourcePresentation E Z X)
    (fw : ∀ {r : ℕ} (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb]
      (i : Fin r) (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i)), characterSection84 E emb i q)
    {dim l : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    {base : fieldSource K ⟶ E.total}
    (hx : pointSupport E.total base ∈ Z)
    {power : ℕ} (hp : 2 ≤ power)
    {L : Type} [Field L] [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ]
    (k d : ℕ) {α T' : ℝ} (hα : 0 ≤ α) (hT : 0 ≤ T') (cGrid Cmin : ℝ) :
    let C := receivingRegular E Z X hx
    ∀ (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
      (hD : ∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
        ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
          sectionValue C.U (D i s) y.toMul.left hy)
      (P : Fin n → ρ → MvPolynomial ρ K)
      (hP : letI := (sectionConstants C).toAlgebra
            ∀ i j, aeval C.coord (P i j) = D i (C.coord j)),
    ∃ b : ℕ, ∀ m aux, PaperScale m aux → ∀ᶠ j in atTop,
      receiveRowsAt (L := L) E C e exp t bix ιe D k power d α T' cGrid Cmin b (m j) (aux j) := by
  intro C D hD P hP
  obtain ⟨Idx,inst,f,i,hi,hC⟩ := presentedOpen E Z X present hx
  obtain ⟨B,hB,degree,hbudget⟩ := fieldBudget bix P
  apply PaperScale.uniform (receiveRowsAt (L := L) E C e exp t bix ιe D k power d α T' cGrid Cmin)
  intro m aux scale
  obtain ⟨b,hb⟩ := (pureReceiveNodes hexp onto bix ιe e f i hi C t D hD hC scale hp hα hT hB
    degree (d+6) k).exists
  let C₀ := max Cmin (receiveExponent d k b T' + 45)
  have hc : ((d+6+18:ℕ):ℝ) ≤ C₀ := by
    refine le_trans ?_ (le_max_right _ _)
    unfold receiveExponent
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) b]
  refine ⟨b,?_⟩
  filter_upwards [hb C₀ cGrid hc, receiveWidth scale hp hα hT (d+6) k b,
    eventualReceiveDegree scale hα d,
    zeroChart (L := L) E e exp hexp onto ker t Z X present fw bix ιe hx hp scale]
    with j run width degreeQ chart
  unfold receiveRowsAt
  intro R N J prec sz ℓ order C₁ ε W
  obtain ⟨hl,hr,hn,hm,side⟩ := width
  obtain ⟨hord,hord',hq,hmass⟩ := degreeQ
  obtain ⟨hN,hchart⟩ := chart
  refine ⟨hl,hr,hn,hm,side.trans ?_,hord,hN,?_⟩
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (le_max_right _ _))
      (by unfold precision; positivity)
  intro nz F Ω _ _ _ _ _ label hlab hinj ho q freq hdeg hsize Ψ χ shift i₀ φ
  obtain ⟨bad,hbad,hkeep⟩ := @hchart nz
  have old := hkeep label hlab hinj ho
  obtain ⟨mass,deg⟩ := hbudget (F := F)
  unfold PureReceiveNodesAt at run
  exact @run nz F Ω L _ _ _ _ _ _ _ (IsScalarTower.toAlgHom K L ℂ) label hlab hinj ho
    order ⌊(m j:ℝ)*R^(d+3)⌋₊ q freq P hP bad hbad old mass deg
    (fun u => (hmass (q u) (hdeg u) (hsize u)).2)
    (fun u => (hmass (q u) (hdeg u) (hsize u)).1) hord' hq shift i₀ φ
#print axioms uniformReceiveRows
end Q484.QuantTheta
