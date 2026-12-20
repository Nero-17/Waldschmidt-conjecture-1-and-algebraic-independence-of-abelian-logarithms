import Q484.HeightFull.RankStopSectionRowStage
namespace Q484.Height
open Q484.Signed.Direct
open Q484.HeightGrid Q484.Local Q484.Smooth Q484.AddChange Q484.Mixed NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
open Q484.Crystal Q484.Height Finset Q484.Readout Q484.Scales Filter
variable {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
open Q484.Height.MarkedProjection Q484.CrystalFull
open Q484.Height.ComplexFactor Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open WeierstrassCurve.Affine
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
open Q484.Geometry CategoryTheory AlgebraicGeometry Q484.MovingCompare
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
open Q484.Projection.ProjectiveChart Q484.HeightFull Q484.Main Q484.FourierCut

open Q484.PositiveSection Q484.QuantTheta Q484.CompareFull Q484.Arch
local instance sectionConstructLabFinite {I : Type} [LinearOrder I] [Fintype I] :
    ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype
open Q484.HeightFull.MarkedArchClassical Q484.ChartPhysical Q484.AddSection Q484.AddGraph
local notation "L₀" => Labels (upperMarks (I:=I))
local notation "J" => PairIndex I
local notation "Idx" => (I ⊕ (Bool × Fin 2))
set_option maxHeartbeats 6000000
open Q484.CompareFull.Split Q484.HeightDisk Q484.ReceivingFull Q484.Signed Q484.Criterion
open scoped CategoryTheory.MonObj
def rankStopSectionRowConstructSpec {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (M : ManyNodeVectorModel K) {g₂ : K}
    (data : MarkedArchClassical M.E M.e M.s M.c g₂)
    (n : ℕ) (ix : Fin d ≃ Col I J) (E₀ : EllipticChart L₀)
    {G : Type*} [AddCommGroup G] (exp : ℂ →+ G)
    (t : I → K) (imag : K) (r : ℕ) (extra : ℕ)
    (z tC : I → ℂ) (γ₀ : J → ℂ)
    (m : ℕ) (C : ℝ) {F : Type} [Field F] [NumberField F] [Algebra K F] [Algebra F ℂ]
    [NeZero (m^(2*r))] (β₁ : killedBy (m^(2*r)) (M.A.pointsOver F) ≃+ ZMod (m^(2*r)) × ZMod (m^(2*r)))
    (root : ZMod (m^(2*r)) ≃+ killedBy (m^(2*r)) (Additive Fˣ))
    (Wbase : WeierstrassCurve ℚ) (W₁ T₁ : PowerSeries ℚ)
    (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p] Cp]
    (x : MarkParam I J → ℚ_[p]) (z₀ : I → ℚ) : Prop :=
    let N := m^(2*r)
    let bb := twistLiftColumns z tC
    let R := smoothR m
    let q₁ := ⌊(N:ℝ)^(1:ℝ)⌋₊
    let recv := receivingPlaces F place
    let τ₀ := IsScalarTower.toAlgHom ℚ F ℂ

    ∀ {E : Type} [AddCommGroup E] 
      [DistribMulAction (F ≃ₐ[K] F) E] 
      [DistribMulAction (F ≃ₐ[K] F) (M.A.pointsOver F)]
      (W : WeierstrassCurve.Affine K)
      (π : I → E →+ M.A.pointsOver F) (marks : I → M.A.points)

      (φ : M.A.pointsOver F →+ Point (W.baseChange F)) (inj : Function.Injective φ)
      (compat : ∀ z x y h, φ z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
      (a' b' : K) (image : Set.range M.e = ↑(vectorCubicSet a' b'))
      (pv : E →+ (I → M.E.ambientPoints F))
      (tor : ZMod N → E → (Fin 2 → M.A.pointsOver F) → (Fin 2 → M.A.pointsOver F) →
        ∀ i, Labels (upperMarks (I:=I)) i → F)
      (P₀ Q : E) (hQ : N • Q = P₀) (basis : killedBy N E ≃+ TorsionCoords I N)
      (proj : ∀ (v : killedBy N E) i, π i v.val = (β₁.symm ((basis v).1 i)).val)
      (Y₀ : ∀ i, Labels (upperMarks (I:=I)) i → K),
    let periods := fun _ : Idx => data.periods
    let g := fun _ : Idx => g₂
    let mark := fun (i : I) (j : upperMarks i) => restrictPoints M.A.variety (fieldPointArrow K F) (marks j.val)
    let base := AddMonoidHom.pi π
    let c₀ := fun i => (gridAffineX W (φ (restrictPoints M.A.variety (fieldPointArrow K F) (marks i))))⁻¹
    let vec := ManyNodeVectorModel.vector M M β₁ β₁ pv
    let ok₀ := manyNodeDoubleRows P₀ Q hQ basis β₁ β₁ ix (manyNodeDoubleGood base mark)
    let u₀ := manyNodeDoubleRows P₀ Q hQ basis β₁ β₁ ix (rawWindowMoving W base φ vec)
    let tor₀ := manyNodeDoubleRows P₀ Q hQ basis β₁ β₁ ix (rawWindowTorus W mark φ tor)
    ∀ (geo : ChainNodeWindowReal ix.symm (fun _ => E₀) (twistPeriods data.Λ data.quasi) (twistPeriods data.Λ data.quasi) bb γ₀ periods g Y₀ imag P₀ Q hQ basis β₁ β₁
        W W τ₀ q₁ extra R C recv p base mark φ φ vec tor)
    (inc : M.A.pointsOver F →+ G)
    (hq : ∀ i, inc (π i Q) = exp (z i / N))
    (hm : ∀ v : ℤ × ℤ, inc (β₁.symm (v.1,v.2)).val = exp (data.Λ v / N))
    (hp : ∀ i j, exp (E₀.q (.inl i) j) = inc (mark i j))
    (hz : ∀ i j, (gridAffineX W (φ (mark i j)))⁻¹ = algebraMap ℚ F (z₀ j.val)),
    (∀ bad : Finset (Multiplicative (Fin d → ZMod N)),
      bad.card * (2 * ⌊R⌋₊^40) ≤ Fintype.card (Multiplicative (Fin d → ZMod N)) →
      (∀ y ∉ bad, ok₀ y.toAdd) →
      (∀ y, ok₀ y → ∀ j, base (orbitMarkedPoint Q basis (y ∘ ix.symm)) j ≠ 0) →
      ∀ v : ↥(primesOverFinset place (𝓞 F)),
      ∃ ρ : receiveField F p place v →+* Cp, (∀ a, ‖ρ a‖ = ‖a‖) ∧
      ∃ (keep : Multiplicative (Fin d → ZMod N) → Prop)
        (except : BoundedFrequency d m → Finset (Multiplicative (Fin d → ZMod N))),
      (∀ u, (except u).card * ⌊R⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod N))) ∧
      (∀ u y, y ∉ except u → ok₀ y.toAdd ∧ keep y) ∧
      chosenTowerLocal p ix (chosenTowerLabel M.E M.e β₁)
        (chosenTowerCoord (N:=N) (F:=F) M.E M.e M.s M.c M.k) root
        (ρ.comp (algebraMap F (receiveField F p place v))) n (algebraMap ℚ_[p] Cp ∘ x)
        (algebraMap ℚ F (Wbase.c₄/12))
        (PowerSeries.map (algebraMap ℚ F) (scalarSeries (longX W₁⁻¹ T₁ Wbase.b₂)))
        (fun j => algebraMap ℚ F (z₀ j)) (algebraMap K F ∘ t)
        (fun y => keep (Multiplicative.ofAdd y)) u₀ tor₀) → rankStopSectionRowStage p place M data n ix E₀ exp t imag r extra z tC γ₀ m C β₁ root Wbase W₁ T₁ Cp x z₀
theorem rankStopSectionRowConstruct {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (M : ManyNodeVectorModel K) {g₂ : K}
    (data : MarkedArchClassical M.E M.e M.s M.c g₂)
    (n : ℕ) (ix : Fin d ≃ Col I J) (E₀ : EllipticChart L₀)
    {G : Type*} [AddCommGroup G] (exp : ℂ →+ G)
    (t : I → K) (imag : K) (r : ℕ) (extra : ℕ)
    (z tC : I → ℂ) (γ₀ : J → ℂ)
    (m : ℕ) (C : ℝ) {F : Type} [Field F] [NumberField F] [Algebra K F] [Algebra F ℂ]
    [NeZero (m^(2*r))] (β₁ : killedBy (m^(2*r)) (M.A.pointsOver F) ≃+ ZMod (m^(2*r)) × ZMod (m^(2*r)))
    (root : ZMod (m^(2*r)) ≃+ killedBy (m^(2*r)) (Additive Fˣ))
    (Wbase : WeierstrassCurve ℚ) (W₁ T₁ : PowerSeries ℚ)
    (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p] Cp]
    (x : MarkParam I J → ℚ_[p]) (z₀ : I → ℚ) :
    rankStopSectionRowConstructSpec p place M data n ix E₀ exp t imag r extra z tC γ₀ m C β₁ root Wbase W₁ T₁ Cp x z₀ :=
  @fun E grp act actB W bases marks φ inj compat a' b' image pv tor P₀ Q hQ basis proj Y₀
    geo inc hq hm hp hz per goal receive =>
      @receive E grp act actB W bases marks φ inj compat a' b' image pv tor P₀ Q hQ basis proj Y₀
        geo inc hq hm hp hz per
#print axioms rankStopSectionRowConstruct
end Q484.Height
