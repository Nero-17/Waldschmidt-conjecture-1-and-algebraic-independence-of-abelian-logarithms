import Q484.HeightFull.RankStopMassCharacter
import Q484.HeightFull.RankStopSectionRowSources
import Q484.HeightFull.RankStopSectionExp
import Q484.HeightFull.RankStopSectionJointSpec
import Q484.HeightFull.RankStopSectionAt
import Q484.HeightFull.RankStopSectionFW
import Q484.HeightFull.RankStopSectionRows
import Q484.HeightFull.RankStopSectionDoubleGrid
import Q484.HeightFull.RankStopTowerUniform
import Q484.HeightFull.RankStopSectionGen
import Q484.HeightFull.RankStopSectionLetter
import Q484.HeightFull.RankStopSectionEndpoint
import Q484.SignedFull.DirectPsiRankStopWindow
import Q484.Scales.IdentityScale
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
local instance sectionLayerLabFinite {I : Type} [LinearOrder I] [Fintype I] :
    ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype
open Q484.HeightFull.MarkedArchClassical Q484.ChartPhysical Q484.AddSection Q484.AddGraph
local notation "L₀" => Labels (upperMarks (I:=I))
local notation "J" => PairIndex I
local notation "Idx" => (I ⊕ (Bool × Fin 2))
set_option maxHeartbeats 6000000
open Q484.CompareFull.Split Q484.HeightDisk Q484.ReceivingFull Q484.Signed Q484.Criterion
open scoped CategoryTheory.MonObj
def rankStopSectionRowLayer {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (M : ManyNodeVectorModel K) {g₂ : K}
    (data : MarkedArchClassical M.E M.e M.s M.c g₂)
    (n : ℕ) (ix : Fin d ≃ Col I J) (E₀ : EllipticChart L₀)
    {G : Type*} [AddCommGroup G] (exp : ℂ →+ G)
    (t : I → K) (imag : K) (r : ℕ) (ε : ℝ) (extra : ℕ)
    (z tC : I → ℂ) (γ₀ : J → ℂ) (seq : ℕ → ℕ)
    {L : Type} [Field L] [Algebra K L] (τK : L →ₐ[K] ℂ)
    (fields : ℕ → IntermediateField K L)
    [fin : ∀ i, FiniteDimensional K (fields i)] [normal : ∀ i, Normal K (fields i)]
    (β : ∀ i, killedBy (seq i^(2*r)) (M.A.pointsOver (fields i)) ≃+ ZMod (seq i^(2*r)) × ZMod (seq i^(2*r)))
    (roots : ∀ i, ZMod (seq i^(2*r)) ≃+ killedBy (seq i^(2*r)) (Additive (fields i)ˣ))
    (Wbase : WeierstrassCurve ℚ) (W₁ T₁ : PowerSeries ℚ)
    (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p] Cp]
    (x : MarkParam I J → ℚ_[p]) (z₀ : I → ℚ) : Prop :=
    let bb := twistLiftColumns z tC
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
    let m := seq i
    let N := m^(2*r)
    let R := smoothR m
    let q₁ := ⌊(N:ℝ)^ε⌋₊
    let F := ↥(fields i)
    letI : NumberField F := towerNumberField K (fields i)
    let τ₀ := (τK.comp (fields i).val).restrictScalars ℚ
    let recv := receivingPlaces F place
    let β₁ := β i
    let root := fun u => ((roots i u).val.toMul : F)
    ∀ [NeZero N] (goal : Prop), (
    ∀ {E : Type} [AddCommGroup E] [DecidableEq F] [Algebra F ℂ]
      [DistribMulAction (F ≃ₐ[K] F) E] 
      [DistribMulAction (F ≃ₐ[K] F) (M.A.pointsOver F)]
      (W : WeierstrassCurve.Affine K)
      (π : I → E →+ M.A.pointsOver F) (marks : I → M.A.points)
      (mark : ∀ i : I, upperMarks i → M.A.pointsOver F)
      (markEq : ∀ i j, mark i j = restrictPoints M.A.variety (fieldPointArrow K F) (marks j.val))
      (φ : M.A.pointsOver F →+ Point (W.baseChange F)) (inj : Function.Injective φ)
      (compat : ∀ z x y h, φ z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
      (a' b' : K) (image : Set.range M.e = ↑(vectorCubicSet a' b'))
      (pv : E →+ (I → M.E.ambientPoints F))
      (tor : ZMod N → E → (Fin 2 → M.A.pointsOver F) → (Fin 2 → M.A.pointsOver F) →
        ∀ i, Labels (upperMarks (I:=I)) i → F)
      (P₀ Q : E) (hQ : N • Q = P₀) (basis : killedBy N E ≃+ TorsionCoords I N)
      (proj : ∀ (v : killedBy N E) i, π i v.val = (β₁.symm ((basis v).1 i)).val)
      (periods : I ⊕ (Bool × Fin 2) → FW.Periods)
      (g : I ⊕ (Bool × Fin 2) → K) (Y₀ : ∀ i, Labels (upperMarks (I:=I)) i → K)
,
    let base := AddMonoidHom.pi π
    let c₀ := fun i => (gridAffineX W (φ (restrictPoints M.A.variety (fieldPointArrow K F) (marks i))))⁻¹
    let vec := ManyNodeVectorModel.vector M M β₁ β₁ pv
    let gen := fun y : Fin d → ZMod N => chosenGeneratorPoint ix (chosenTowerLabel M.E M.e β₁)
      (chosenTowerCoord M.E M.e M.s M.c M.k) root (Multiplicative.ofAdd y)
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
        (chosenTowerCoord (N:=N) (F:=F) M.E M.e M.s M.c M.k) (roots i)
        (ρ.comp (algebraMap F (receiveField F p place v))) n (algebraMap ℚ_[p] Cp ∘ x)
        (algebraMap ℚ F (Wbase.c₄/12))
        (PowerSeries.map (algebraMap ℚ F) (scalarSeries (longX W₁⁻¹ T₁ Wbase.b₂)))
        (fun j => algebraMap ℚ F (z₀ j)) (algebraMap K F ∘ t)
        (fun y => keep (Multiplicative.ofAdd y)) u₀ tor₀) → goal) → goal
theorem rankStopSectionRowLayerActual {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (M : ManyNodeVectorModel K) {g₂ : K}
    (data : MarkedArchClassical M.E M.e M.s M.c g₂)
    (n : ℕ) (ix : Fin d ≃ Col I J) (E₀ : EllipticChart L₀)
    {G : Type*} [AddCommGroup G] (exp : ℂ →+ G)
    (t : I → K) (imag : K) (r : ℕ) (ε : ℝ) (extra : ℕ)
    (z tC : I → ℂ) (γ₀ : J → ℂ) (seq : ℕ → ℕ)
    {L : Type} [Field L] [Algebra K L] (τK : L →ₐ[K] ℂ)
    (fields : ℕ → IntermediateField K L)
    [fin : ∀ i, FiniteDimensional K (fields i)] [normal : ∀ i, Normal K (fields i)]
    (β : ∀ i, killedBy (seq i^(2*r)) (M.A.pointsOver (fields i)) ≃+ ZMod (seq i^(2*r)) × ZMod (seq i^(2*r)))
    (roots : ∀ i, ZMod (seq i^(2*r)) ≃+ killedBy (seq i^(2*r)) (Additive (fields i)ˣ))
    (Wbase : WeierstrassCurve ℚ) (W₁ T₁ : PowerSeries ℚ)
    (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p] Cp]
    (x : MarkParam I J → ℚ_[p]) (z₀ : I → ℚ)
    (himages : ∀ i, let F := ↥(fields i)
      letI : NumberField F := towerNumberField K (fields i)
      let τ₀ := (τK.comp (fields i).val).restrictScalars ℚ
      τ₀ (algebraMap K F imag) = Complex.I ∧
      τ₀ (algebraMap K F g₂) = E₀.g₂ ∧
      ∀ a j, τ₀ (algebraMap K F (t (windowUpperLabels I ⟨a,j⟩).val.2)) = E₀.Y (E₀.q a j))
    (hroot : ∀ i, ((τK.comp (fields i).val).restrictScalars ℚ) ((roots i 1).val.toMul : fields i) =
        Complex.exp (2 * Real.pi * Complex.I / ((seq i ^ (2*r) : ℕ):ℂ)))
    (layer : rankStopSectionRowLayer p place M data n ix E₀ exp t imag r ε extra z tC γ₀ seq
      τK fields β roots Wbase W₁ T₁ Cp x z₀) :
    rankStopSectionRowSources p place M data n ix E₀ exp t imag r ε extra (twistLiftColumns z tC) γ₀ seq
      τK fields β roots Wbase W₁ T₁ Cp x z₀ := by
  obtain ⟨C,hC,event⟩ := layer
  refine ⟨C,hC,event.mono ?_⟩
  intro i site
  refine @fun nz goal use => ?_
  let N := seq i^(2*r)
  letI : NeZero N := nz
  let F := ↥(fields i)
  letI : NumberField F := towerNumberField K (fields i)
  let τ₀ := (τK.comp (fields i).val).restrictScalars ℚ
  refine @site nz goal ?_
  refine @fun E grp dec alg act actB W π marks mark hv φ hf compat a' b' image pv tor P₀ Q hQ basis proj
    periods g Y₀ geo inc hq hm hp hz localData => ?_
  letI : AddCommGroup E := grp
  letI : DecidableEq F := dec
  letI : Algebra F ℂ := alg
  letI : DistribMulAction (F ≃ₐ[K] F) E := act
  letI : DistribMulAction (F ≃ₐ[K] F) (M.A.pointsOver F) := actB
  have row (v : killedBy N E) : (basis v).1 = coordinateKilledBy N I (β i)
      (torsionProjection N (AddMonoidHom.pi π) v) := by
    apply (coordinateKilledBy N I (β i)).symm.injective
    rw [AddEquiv.symm_apply_apply]
    exact Subtype.ext (funext fun j => (proj v j).symm)
  have joint := rankStopSectionExp ix E₀ data.Λ data.quasi z tC γ₀ P₀ Q hQ basis (β i) π mark proj exp inc hq hm hp
  have std := (rankStopMassCharacter_spec (roots i) d τ₀ (hroot i)).2.2.1
  exact @use E grp dec alg act actB W (AddMonoidHom.pi π) marks mark hv φ hf compat a' b' image pv tor P₀ Q hQ basis row
    periods g Y₀ geo (himages i).1 std (himages i).2.1 (himages i).2.2 joint
    (funext fun j => by simpa only [hv] using hz j ⟨j,le_rfl⟩) localData
#print axioms rankStopSectionRowLayerActual
end Q484.Height
