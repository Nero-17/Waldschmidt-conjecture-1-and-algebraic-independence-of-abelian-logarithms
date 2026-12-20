import Q484.Main.ThreeFourN7Paper
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.ChartPhysical
open Q484.Main Q484.Compression Q484.Corners
open Q484.Readout Q484.Scales Topology
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] VectorExtension.ambientTopology
set_option maxRecDepth 4096

open Q484.Upper Q484.Division
variable {K Ω L : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (eₚ : (Fin n → L) → E.ambientPoints L) (v : Fin n → L)
    {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
    (C : RegularChart E.total base ρ) (B : ℝ)
    {k : ℕ} {m : ℕ → ℕ} {D : ℕ → IntermediateField K Ω}
    {Q : ∀ r, fieldRows E.total (D r)}
    {label : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (D r)}


open Q484.MovingCompare IsDedekindDomain
open scoped Fin.CommRing


open Q484.FourierCut Q484.Tubes Q484.Stopping
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 80000
set_option Elab.async false
open Q484.General Q484.Criterion Q484.Tensor Q484.ReceivingFull
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000
set_option linter.unusedVariables false
def ThreeFourDenResult23 (im : K) (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (aux : ℕ → ℕ) (α : ℝ)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (padding : ℝ) (paper : Bool)
    : Prop :=
    let t := baseCoordinates ℂ params good
    let g := Module.finrank K (lieSpace A.variety A.origin)
    let l := Fintype.card (Fin 1 × Letter (Fin n))
    let h := flattenShift n
    let dir := symbolDirections (shiftBasisMatrix h period t mark)
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧
    ∃ (cc d₀ D₀ d w₀ : ℕ) (Q₀ : ℝ), k+75+⌈padding⌉₊ ≤ d₀ ∧ 1 ≤ Q₀ ∧
    EverySample (n := n) E C aux α d₀ k m ∧
    let a := d₀+2+(62*(g+1)+4)
    let expo := 3*(((g:ℝ)+5)*65)+1
    ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let M := ⌈precision 0 (m j) (aux j) * R ^ ((d₀+1:ℕ):ℝ)⌉₊
    let N := m j ^ k
    0 < N ∧ ∀ [NeZero N],
    letI : NumberField (D j) := towerNumberField K (D j)
      ∀ {F : Type} [Fintype F] (freq : F → Fin l → ℤ),
        (∀ w i, ‖(freq w i : ℂ)‖ ≤ (m j:ℝ)) →
        let J := sectionOrder paper (m j) k
        let S := jetIndices l J
        let Y := JetIndex l J × FullGrid (Fin n) N
        let idx := globalJetOrder (FullGrid (Fin n) N) l J
        ∃ raw : F → Matrix Y Y (D j),
          (∀ w, polynomialRowBits C params good (Q j) (label j) (h.symm (.inl ())) (shiftBlock h) idx M (((n+1)*(D₀+d+2)+2)*(M+1)*(Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) + w₀ * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1) D₀ d Q₀ im ‖shiftDelta (shiftBasisDelta h period t mark) (freq w)‖ (raw w)) ∧
    let t' := 62*(g+1)+4
    let W := (m j:ℝ)*R^((d₀+2+t'+130:ℕ):ℝ)
    ∃ U : Matrix Y Y (D j),
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (cc:ℝ)) ∧
      letterRates p place W (fun i : Option F => Option.elim i 1 raw * U) ∧
      let letters := BoundedAlphabet (F × (Fin k × Unit)) k (m j)
      let deg := ((n+1)*(D₀+d+2)+2)*(M+1)
      let bitsMax := deg*(Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) + w₀ * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1
      let Hq := (bitsMax:ℝ)*Real.log 2 + Real.log (max 1
        (Real.exp (((↑(n+1 : ℕ) : ℝ)*(3+Real.log Q₀)+2)*M) * Real.exp ((m j:ℝ)*R) + 2))
      ∃ (poly : letters → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) (D j))
        (bits : letters → ℕ),
        (∀ u, raw (trueIndex u).1.1 = shiftedJet S idx 1
          (letterCoeff (poly u) ∘ letterCoordinates C (Q j) (label j) (h.symm (.inl ())) (shiftBlock h) Δ)) ∧
        (∀ u, (poly u).totalDegree ≤ deg) ∧
        jointEnvelope (K := D j) (fun z => ∃ u i, (poly u).coeff i = z) Hq ∧
        (∀ (σ : (D j) →+* ℂ) u i, ‖σ ((poly u).coeff i)‖ ≤ Real.exp Hq) ∧
        (∀ u, bits u ≤ bitsMax) ∧
        (∀ u i, ∃ b c : ℤ, (2 : D j)^(bits u) * (poly u).coeff i =
          (b : D j) + (c : D j) * algebraMap K (D j) im)

theorem threeFourDen23 (im : K) (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (aux : ℕ → ℕ) (α : ℝ)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (height c b₁ e₁ : ℕ) (B H₀ G₁ radius rad Hw : ℝ) (padding : ℝ := 0) (paper : Bool := false)
    (boxed : ThreeFourBoxedN7 (k := k) (m := m) (D := D) (Q := Q) (label := label)
      E C im p place R₀ params good period exp mark aux α Δ height c b₁ e₁ B H₀ G₁ radius rad Hw padding paper) :
    ThreeFourDenResult23 (k := k) (m := m) (D := D) (Q := Q) (label := label)
      E C im p place R₀ params good period mark aux α Δ padding paper := by
  unfold ThreeFourDenResult23
  unfold ThreeFourBoxedN7 at boxed
  intro t g l h dir
  refine Exists.elim boxed fun B₀ hB => ?_
  refine Exists.elim hB.2 fun cc hc => ?_
  refine Exists.elim hc fun d₀ hd₀ => ?_
  refine Exists.elim hd₀ fun D₀ hD => ?_
  refine Exists.elim hD fun d hd => ?_
  refine Exists.elim hd fun w₀ hw => ?_
  refine Exists.elim hw fun Q₀ rest => ?_
  refine ⟨B₀,hB.1,cc,d₀,D₀,d,w₀,Q₀,rest.1,rest.2.1,rest.2.2.1,?_⟩
  filter_upwards [rest.2.2.2.2 l h] with j stage
  intro R M N
  refine ⟨stage.2.2.2.1,?_⟩
  intro nz
  letI : NumberField (D j) := towerNumberField K (D j)
  intro F inst freq hf
  refine Exists.elim (@stage.2.2.2.2 nz) fun bad hb => ?_
  refine Exists.elim hb.2.2 fun hinj hi => ?_
  refine Exists.elim hi fun ho hh => ?_
  refine Exists.elim hh fun hfix build => ?_
  refine Exists.elim (build freq hf) fun raw data => ?_
  refine Exists.elim data.2.2 fun U hu => ?_
  refine ⟨raw,data.1,U,hu.1,hu.2.1,?_⟩
  refine Exists.elim (stage.1 (label j) (Q j) (conjugateEmbedding K (D j) Ω 1)
    im stage.2.1 freq hf raw U data.1 hu.1 hu.2.1) fun poly hp => ?_
  refine Exists.elim hp fun bits hb' => ?_
  exact ⟨poly,bits,hb'.1,hb'.2.1,hb'.2.2.1,hb'.2.2.2.1,hb'.2.2.2.2.1,hb'.2.2.2.2.2.1⟩

#print axioms threeFourDen23
end Q484.ChartPhysical
