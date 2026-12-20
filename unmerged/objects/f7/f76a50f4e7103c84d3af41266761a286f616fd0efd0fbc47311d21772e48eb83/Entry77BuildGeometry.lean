import Q484.Katz.Entry77PureChart
open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Katz
open Q484.JointCrystal
open Q484.Height Q484.Division
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits
open Filter Q484.Mixed Q484.Projection.ProjectiveChart

open Q484.SingleCrystal Q484.Smooth Q484.Tensor Q484.Compression Q484.MovingCompare Q484.General Q484.Scales
set_option maxHeartbeats 4800000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
local instance entry77BuildPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
open Q484.Criterion NumberField
open scoped TensorProduct
attribute [local instance] WindowTorus.group WindowTorus.comm

variable {L : Type} [Field L] [CharZero L] [DecidableEq L] [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L]
    {T₀ : Type} [Field T₀] [CharZero T₀]
    {prime : ℕ} [Fact prime.Prime]

attribute [local instance] Entry77EmptyPullback.group Entry77EmptyPullback.comm
  Entry77EmptyPullback.finiteType Entry77EmptyPullback.sGroup Entry77EmptyPullback.sComm
  Entry77EmptyPullback.fMon Entry77EmptyPullback.uMon Entry77EmptyPullback.vMon
  Entry77EmptyPullback.iMono Entry77EmptyPullback.iMon

open Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Arch Q484.Local Q484.HeightFull Q484.AddChange
open scoped NumberField Classical Matrix
attribute [local instance] modeLabelsFintype
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency true
def Entry77PointPrice
    {I K : Type} [IsEmpty I] [LinearOrder I] [Fintype I]
    [Field K] [NumberField K] [Algebra K L] [IsGalois K L] [Algebra L ℂ]
    [DecidableEq K] (W W₀ : WeierstrassCurve.Affine K) [W.IsElliptic]
    [Algebra K ℂ] [IsScalarTower K L ℂ]
    (A₀ A₁ : AbelianVariety K)
    (d₀ : CurveBetti W₀ L) (d₁ : CurveBetti W L)
    (b₀ : A₀.pointsOver L ≃+ Point (W₀.baseChange L))
    (b₁ : A₁.pointsOver L ≃+ Point (W.baseChange L))
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    [Finite (PairIndex I)] [IsAlgClosure K L]
    (p : ℕ) (place : Ideal (𝓞 K)) [place.IsMaximal]
    {Aπ : Type*} [AddCommGroup Aπ] (Dchart : WindowTowerChart Aπ I)
    (g₂ : I ⊕ (Bool × Fin 2) → K) (Y : ∀ i, (Labels (upperMarks (I := I))) i → K) (imag : K)
    (Csample : ℝ) : Prop :=
  ∀ (F : IntermediateField K L) [FiniteDimensional K F] [Normal K F],
  letI : NumberField F := towerNumberField K F
  letI : IsScalarTower ℚ K F := by infer_instance
  letI : IsGalois K F := towerGalois K F
  letI : Fintype (F ≃ₐ[K] F) := Fintype.ofFinite _
  ∀ (Z : Type) [AddCommGroup Z] [Subsingleton Z] [DistribMulAction (F ≃ₐ[K] F) Z]
    (N : ℕ) [NeZero N], ¬ p ∣ N →
  ∀ (P Q : Z) (hQ : N • Q = P) (c : killedBy N Z ≃+ TorsionCoords I N)
    (β₀ : killedBy N (A₀.pointsOver F) ≃+ ZMod N × ZMod N)
    (β : killedBy N (A₁.pointsOver F) ≃+ ZMod N × ZMod N),
    (∀ z, β₀ z = d₀.basis N (NeZero.ne _) (torsionProjection N
      (b₀.toAddMonoidHom.comp (towerPoints K F L A₀.variety)) z)) →
    (∀ z, β z = d₁.basis N (NeZero.ne _) (torsionProjection N
      (b₁.toAddMonoidHom.comp (towerPoints K F L A₁.variety)) z)) →
    ∀ (x : ℝ) (q : ℕ), Fintype.card (CurveBoxBlock I)*q ≤ N^2 →
    ∃ Wref Wmov : WeierstrassCurve.Affine K,
      ChainNodeReal (Fintype.equivFin (Col I (PairIndex I))) Dchart.chart Dchart.Ω₀ Dchart.Ω₁ 0 0 Dchart.periods g₂ Y imag
        P Q hQ c β₀ β Wref Wmov (IsScalarTower.toAlgHom ℚ F ℂ) q (Fintype.card (CurveBoxBlock I)) x Csample
        (receivingPlaces F place)

theorem entry77BuildGeometry
    {I K : Type} [IsEmpty I] [LinearOrder I] [Fintype I]
    [Field K] [NumberField K] [Algebra K L] [IsGalois K L] [Algebra L ℂ]
    [DecidableEq K] (W W₀ : WeierstrassCurve.Affine K) [W.IsElliptic]
    [Algebra K ℂ] [IsScalarTower K L ℂ]
    (reference : CurvePresentation W₀ L) (moving : CurvePresentation W L)
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    [Finite (PairIndex I)] [IsAlgClosure K L]
    (place : Ideal (𝓞 K)) [place.IsMaximal]
    {Aπ : Type*} [AddCommGroup Aπ] (Dchart : WindowTowerChart Aπ I)
    (g₂ : I ⊕ (Bool × Fin 2) → K) (Y : ∀ i, (Labels (upperMarks (I := I))) i → K) (imag : K)
    (Csample ε : ℝ) (m N : ℕ → ℕ) [∀ r, NeZero (N r)]
    (cop : ∀ᶠ r in atTop, ¬ prime ∣ N r)
    (price : Entry77PointPrice W W₀ reference.A moving.A reference.betti moving.betti reference.b moving.b
      prime place Dchart g₂ Y imag Csample) :
    Entry77ChartGeometry W W₀ reference moving place Dchart g₂ Y imag Csample ε 1 1
      (Fintype.card (CurveBoxBlock I)) m N := by
  let h := entry77EmptyPullback I moving.A.variety
  intro M hM hn
  letI : ∀ t, FiniteDimensional K (M t) := hM
  letI : ∀ t, Normal K (M t) := hn
  letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
  letI : ∀ t, IsScalarTower ℚ K (M t) := fun t => by infer_instance
  letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
  letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
  dsimp only
  intro Q hQ fixing β₀ β c matchB
  filter_upwards [cop] with r hr
  intro q _ hq _ _ _
  haveI : IsEmpty (PairIndex I) := ⟨fun j => isEmptyElim j.val.1⟩
  haveI : Subsingleton (schemePoints h.G (Over.mk (fieldSpecMap K (M r)))) :=
    (schemeFibreEquiv (L:=↥(M r)) h.f h.u h.v h.sq).injective.subsingleton
  exact price (M r) _ (N r) hr _ (Q r) (hQ r) (c r) (β₀ r) (β r)
    (matchB.1 r) (matchB.2.1 r) (smoothR (m r)) q (by simpa only [mul_one] using hq)
#print axioms entry77BuildGeometry
end Q484.Katz
