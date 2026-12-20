import Q484.Katz.Entry77GridRowActual
import Q484.Katz.GridRowReduced
import Q484.Katz.Entry77GridAssembleFull
import Q484.JointCrystal.ManyPairVectorModel
namespace Q484.Katz
open Q484.JointCrystal Q484.Height.ComplexFactor Q484.HeightFull Q484.Crystal Q484.CrystalFull
open Q484.HeightGrid Q484.Height Q484.Height.MarkedProjection Q484.Height.SigmaPeriods
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjectionData
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
variable {L M : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field M] [NumberField M] [Algebra L M]
    [Algebra M ℂ] [IsScalarTower L M ℂ] [DecidableEq M] {n : ℕ} [NeZero n]
    {E : WeierstrassCurve L} (a : Entry77GridReadout L M E)
local notation "W" => markedShort (E.c₄/12) (E.c₆/216)

def Entry77RealInput19 (n : ℕ) [NeZero n] (A : ℝ) (den k : ℕ) : Prop :=
    Nat.card (killedBy n ((W).baseChange M).Point) = n^2 ∧
    (∀ z x y h, a.aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum M) ∈ a.M.e ⁻¹ᵁ U L 2, pivotRatios a.M.e 2 z hy = ![x,y,1]) ∧

    (∀ (β : (killedBy n (a.M.A.pointsOver M)) ≃+ ZMod n × ZMod n) (σ : M →+* ℂ) (u : (killedBy n (a.M.A.pointsOver M))), a.aff u.val ≠ 0 →
      ‖σ (a.M.value (a.M.pure β u.val))‖ ≤ Real.exp (A*(1+Real.log n)) ∧
      ‖σ (gridAffineX W (a.aff u.val))‖ ≤ Real.exp (A*(1+Real.log n)) ∧
      ‖σ (gridAffineY W (a.aff u.val))‖ ≤ Real.exp (A*(1+Real.log n))) ∧
    (∀ (β : (killedBy n (a.M.A.pointsOver M)) ≃+ ZMod n × ZMod n) (u : (killedBy n (a.M.A.pointsOver M))), a.aff u.val ≠ 0 →
      IsIntegral ℤ ((((den*n)^k : ℕ):M)*a.M.value (a.M.pure β u.val)) ∧
      IsIntegral ℤ ((((den*n)^k : ℕ):M)*gridAffineX W (a.aff u.val)) ∧
      IsIntegral ℤ ((((den*n)^k : ℕ):M)*gridAffineY W (a.aff u.val)))
theorem entry77RealRow19 (A : ℝ) (den k : ℕ) (h : Entry77RealInput19 a n A den k) :
    Entry77GridRow a n A den k :=
  entry77GridRowActual a h.1 h.2.1 A den k h.2.2.1 h.2.2.2
end
end Q484.Katz
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Local Q484.Smooth Q484.AddChange Q484.Mixed NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
open Q484.Crystal Q484.Height Finset Q484.Readout Q484.Scales Filter Q484.Katz
open Q484.Height.MarkedProjection Q484.CrystalFull
open Q484.JointCrystal Q484.Height.ComplexFactor
set_option maxRecDepth 14000
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
variable {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    {Base : Type} [Field Base] [NumberField Base]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]

theorem entry77Real19 [IsEmpty I] {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    (e : Fin (d+1) ≃ Col I (PairIndex I)) (eF b a : ℕ) (BF : ℝ) {r : ℕ} (hr : 1 ≤ r)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (extra : ℕ := 0) :
    ∃ c : ℕ, Fintype.card (I ⊕ (Bool × Fin 2)) + extra ≤ c ∧ ∀ᶠ i in atTop,
    let m := seq i
    let N := m^(2*r)
    let R := smoothR m
    let Y := (m:ℝ)*R^(b+a+200)
    ∀ [NeZero N] {F : Type} [Field F] [NumberField F] [Algebra Base F] [IsScalarTower ℚ Base F]
      (_hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)
      {S K : Type} [Fintype S] [Field K] [Algebra K F],
    ∀ (J : ℕ) (pol : S → MvPolynomial Entry77Vars K)
      (vec : Fin (d+1) → Entry77Vars → MvPolynomial Entry77Vars K)
      [Algebra Base ℂ] [Algebra F ℂ] [IsScalarTower Base F ℂ] [DecidableEq F]
      (index : Fin d ≃ Letter Unit) {E₀ E₁ : WeierstrassCurve Base}
    (a₀ : Entry77GridReadout Base F E₀) (a₁ : Entry77GridReadout Base F E₁)
    (A : Option Unit → ℝ) (den' k : Option Unit → ℕ)
    (hA : ∀ i, 0 ≤ A i) (hd : ∀ i, 0 < den' i)
    (row₀ : Entry77RealInput19 a₀ N (A none) (den' none) (k none))
    (row₁ : Entry77RealInput19 a₁ N (A (some ())) (den' (some ())) (k (some ()))),
    let B' := entry77GridCommonBound A N
    let z := entry77GridCommonDen den' k N
    let ok := fun x : Multiplicative (Fin (d+1) → ZMod N) => x.toAdd ∉ entry77GridSmall index N
    ∃ v : Multiplicative (Fin (d+1) → ZMod N) → Values (F:=F) Entry77Labels,
    (∀ x : Multiplicative (Fin (d+1) → ZMod N), x.toAdd ∉ entry77GridSmall index N →
      GridManyValues (algebraMap F ℂ) (v x) (periodForms (manyPairIndex index) (manyPairPeriod index a₀.frame (fun _ => a₁.frame))
        (fun _ => false)) (entry77GridReadoutCharts a₀ a₁) (entry77GridArg x)) ∧
    let W := fun i j => MvPolynomial.map (algebraMap K F) (vec i j)
    ∀ (w : ℕ) (hwdeg : ∀ i j, (W i j).totalDegree ≤ w)
    (G C : ℝ) (hG : 0 ≤ G) (hC : 0 ≤ C)
    (Z : Ideal (𝓞 F)) (hZ : Z ≠ ⊥)
    (hW : ∀ i j m, IdealClears Z ((W i j).coeff m))
    (bits E : ℕ) (G₀ : ℝ)
    (ρ : F →+* ℂ) (ii : K) (hii : ρ (algebraMap K F ii) = Complex.I)
    (hdyadic : ∀ u j, ∃ x y : ℤ, (2:K)^bits * (pol u).coeff j = (x:K)+(y:K)*ii)
    (hG₀ : 0 ≤ G₀) (hcoeff : ∀ (ψ : K →+* ℂ) u j, ‖ψ ((pol u).coeff j)‖ ≤ Real.exp G₀)
    (hE : (E:ℝ) ≤ (m:ℝ)*R^(b+7)) (hJ : (J:ℝ) ≤ (m:ℝ)*R^(b+7))
    (hsize : G₀+bits*Real.log 2 ≤ (m:ℝ)*R^(b+7))
    (hdeg : ∀ u, (pol u).totalDegree ≤ E)
    (hrec : ∀ (t : ↥(receivingPlaces F place)),
      let σ := algebraMap F (receiveField F q place ((receivingIndex F place).symm t))
      ∀ i j m, ‖σ ((W i j).coeff m)‖ ≤ Real.exp G)
    (hfieldMass : ∀ (t : InfinitePlace F) i j,
      simplexMass (MvPolynomial.map t.embedding (W i j)) ≤ C)
    (hrecv : max (Real.log z) (G + w*Real.log z + Real.log q) ≤ R^a)
    (hden : normalizedLogNorm Z + ((w:ℝ)+1)*Real.log z ≤ R^a)
    (harch : Real.log B'+psiRawSlope (d+1) (Fintype.card Entry77Vars) w C (Real.log B')+
      (((d+1:ℕ):ℝ)+1)*Real.log 2 ≤ R^a),
    jetRowCosts (I:=Multiplicative (Fin (d+1) → ZMod N)) q place J
      (fun s y k (_ : Unit) => Q484.HeightFull.jetAtPoint (denom Entry77Labels) vec pol (point (ok y) (v y)) s k)
      R c (Y*R^70) (Y*R^70) (Y*R^70) := by

  obtain ⟨c,hc,hev⟩ := entry77GridRowReduced q place scale e eF b a BF hr hε hε' extra
  refine ⟨c,hc,?_⟩
  filter_upwards [hev] with i hi
  intro m N R Y _ F _ _ _ _ hfield S K _ _ _ J pol vec _ _ _ _ index E₀ E₁ a₀ a₁ A den k hA hd r₀ r₁ B' z ok
  obtain ⟨v,grid,hB,hz,hx,hw,hw',hb,hxI,hwI,hw'I,hbI⟩ :=
    entry77GridAssembleFull index a₀ a₁ A den k hA hd
      (entry77RealRow19 a₀ _ _ _ r₀) (entry77RealRow19 a₁ _ _ _ r₁)
  exact ⟨v,grid,hi (F:=F) hfield J pol vec v ok B' z hB hz hx hw hw' hb hxI hwI hw'I hbI⟩
#print axioms entry77Real19
end Q484.Signed.Direct


