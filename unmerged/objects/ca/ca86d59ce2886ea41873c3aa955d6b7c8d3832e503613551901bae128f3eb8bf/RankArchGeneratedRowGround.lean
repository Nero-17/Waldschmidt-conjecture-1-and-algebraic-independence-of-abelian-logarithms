import Q484.HeightFull.RankStopSectionWindowAt
import Q484.HeightFull.RankStopSectionRowStage
import Q484.HeightFull.RankStopSectionRowBetti
open CategoryTheory Q484.Readout
namespace Q484.JointCrystal
open Q484.Height.SigmaPeriods Q484.Height Q484.HeightFull Q484.Crystal Q484.Height.MarkedProjection
open Q484.Local Q484.Division WeierstrassCurve.Affine NumberField Finset IsDedekindDomain
open Q484.Upper Q484.AddChange Q484.Height.ComplexFactor
open scoped Classical NumberField
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] {d : ℕ}
local notation "WindowLabels" => (upperMarks (I:=I))
local notation "NoLabels" => (fun _ : Fin 2 => Empty)
local notation "Blk" => CurveBoxBlock I
local notation "Idx" => I ⊕ (Bool × Fin 2)


open Q484.Height.MarkedUnit Real
attribute [local instance] modeLabelsFintype


open Q484.HeightGrid Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Projection.ProjectiveChart
open AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 50000
open Q484.Scales Filter
set_option maxHeartbeats 3500000
set_option Elab.async false
set_option pp.maxSteps 70
set_option backward.isDefEq.respectTransparency true
open Q484.PositiveSection Q484.CompareFull Q484.Arch Q484.QuantTheta Q484.CompareFull.Split Q484.AddSection Q484.AddGraph Q484.ChartPhysical Q484.FourierCut Q484.Smooth Q484.Mixed Q484.Signed.Direct Q484.ReceivingFull Q484.Main Q484.Signed Q484.Criterion Q484.HeightDisk
theorem rankArchGeneratedRowGround {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (L : Type) [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [IsUltrametricDist L] [CompleteSpace L]
    [IsAlgClosed L]
    (g₂ g₃ : K)
    (M₁ : ManyNodeVectorModel K)
    (marks : I → M₁.A.points)
    (data : MarkedArchClassical M₁.E M₁.e M₁.s M₁.c g₂)
    {D : Type} [Field D] [Algebra K D] [IsGalois K D] [DecidableEq D]
    [Algebra D ℂ] [IsScalarTower K D ℂ]
    (betti : CurveBetti (markedShort g₂ g₃) D)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (b₁ : M₁.A.pointsOver D ≃+ Point ((markedShort g₂ g₃).baseChange D))
    (m r : ℕ)
    (mult : ℕ) (Wbase : WeierstrassCurve ℚ) (W₁ T₁ : PowerSeries ℚ)
    (x : MarkParam I (PairIndex I) → ℚ_[p]) (z₀ : I → ℚ) (t : I → K)
    (z tC : I → ℂ) (γ₀ : PairIndex I → ℂ)
    (chart : EllipticChart (Labels WindowLabels)) (imag : K) (Y : ∀ i, Labels WindowLabels i → K) :
    let N := m ^ (2*r)
    let R := smoothR m
    ∀ {F Z : Type} [Field F] [NumberField F] [Algebra K F] [FiniteDimensional K F] [Algebra F ℂ] [IsScalarTower K F ℂ] [AddCommGroup Z] [Algebra F D] [IsScalarTower K F D] [IsGalois F D] [IsScalarTower F D ℂ],
    let A₁ := M₁.A.pointsOver F
    ∀ [DistribMulAction (F ≃ₐ[K] F) Z] [DistribMulAction (F ≃ₐ[K] F) A₁]
    [NeZero N]
    (idx : Fin d ≃ Col I (PairIndex I))
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    [(Ideal.span {(p : ℤ)}).IsMaximal]
    (P₀ : Z) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (base : I → Z →+ A₁)
    [((markedShort g₂ g₃).baseChange F).IsElliptic]
    (φ₁ : A₁ →+ Point ((markedShort g₂ g₃).baseChange F))
    (cast₁ : ∀ y, Point.map (W' := markedShort g₂ g₃) (IsScalarTower.toAlgHom K F D) (φ₁ y) =
      b₁ (towerPoints K F D M₁.A.variety y))
    (pv : Z →+ (I → M₁.E.ambientPoints F))
    {T : ∀ i, WindowLabels i → Type} [∀ i j, AddCommGroup (T i j)]
    (pr : ∀ i j, T i j →+ A₁) (κ : ∀ i j, (pr i j).ker ≃+ Additive Fˣ)
    (sec : ∀ i j, A₁ → T i j) (hsec : ∀ i j a, pr i j (sec i j a) = a)
    (lift : ∀ i j, Z →+ T i j),
    let mark := fun (i : I) (j : upperMarks i) =>
      restrictPoints M₁.A.variety (fieldPointArrow K F) (marks j.val)
    let cast := bettiPointCast (bettiComplexEq (markedShort g₂ g₃) F D)
    let u := cast.toAddMonoidHom.comp betti.exp
    let log' := fun a => Function.invFun u (complexPointEmbedding (markedShort g₂ g₃) F a)
    ∀ (Q : Z) (hQ : N • Q = P₀) (root : ZMod N ≃+ killedBy N (Additive Fˣ)),
    let read := (complexPointEmbedding (markedShort g₂ g₃) D).comp
      (b₁.toAddMonoidHom.comp (towerPoints K F D M₁.A.variety))
    let W := markedShort g₂ g₃
    let Ω := twistPeriods data.Λ data.quasi
    let τ := IsScalarTower.toAlgHom ℚ F ℂ
    let vec := ManyNodeVectorModel.vector M₁ M₁ β₁ β₁ pv
    let tor := fun (r : ZMod N) z (_ : Fin 2 → A₁) (b : Fin 2 → A₁) =>
      hpMarkedTor pr κ sec hsec (fun i j => lift i j) r z (fun _ => b)

    let bases := AddMonoidHom.pi base
    let ok₀ := manyNodeDoubleRows P₀ Q hQ basis β₁ β₁ idx (manyNodeDoubleGood bases mark)
    let u₀ := manyNodeDoubleRows P₀ Q hQ basis β₁ β₁ idx (rawWindowMoving W bases φ₁ vec)
    let tor₀ := manyNodeDoubleRows P₀ Q hQ basis β₁ β₁ idx (rawWindowTorus W mark φ₁ tor)
    let chain := ChainDoubleInput P₀ Q hQ basis β₁ β₁ idx Ω Ω (twistLiftColumns z tC) γ₀ (fun _ => chart)
      (fun _ => data.periods) imag (fun _ => g₂) Y W W bases mark φ₁ φ₁ vec tor τ
    let periodic := (∀ bad : Finset (Multiplicative (Fin d → ZMod N)),
      bad.card * (2 * ⌊R⌋₊^40) ≤ Fintype.card (Multiplicative (Fin d → ZMod N)) →
      (∀ y ∉ bad, ok₀ y.toAdd) →
      (∀ y, ok₀ y → ∀ j, bases (orbitMarkedPoint Q basis (y ∘ idx.symm)) j ≠ 0) →
      ∀ v : ↥(primesOverFinset place (𝓞 F)),
      ∃ ρ : receiveField F p place v →+* L, (∀ a, ‖ρ a‖ = ‖a‖) ∧
      ∃ (keep : Multiplicative (Fin d → ZMod N) → Prop)
        (except : BoundedFrequency d m → Finset (Multiplicative (Fin d → ZMod N))),
      (∀ u, (except u).card * ⌊R⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod N))) ∧
      (∀ u y, y ∉ except u → ok₀ y.toAdd ∧ keep y) ∧
      chosenTowerLocal p idx (chosenTowerLabel M₁.E M₁.e β₁)
        (chosenTowerCoord (N:=N) (F:=F) M₁.E M₁.e M₁.s M₁.c M₁.k) root
        (ρ.comp (algebraMap F (receiveField F p place v))) mult (algebraMap ℚ_[p] L ∘ x)
        (algebraMap ℚ F (Wbase.c₄/12))
        (PowerSeries.map (algebraMap ℚ F) (scalarSeries (longX W₁⁻¹ T₁ Wbase.b₂)))
        (fun j => algebraMap ℚ F (z₀ j)) (algebraMap K F ∘ t)
        (fun y => keep (Multiplicative.ofAdd y)) u₀ tor₀)
    ∀ (v : ℂ →+ Point ((W.baseChange F).baseChange ℂ)) (hv : v = u) (hS : chart.S = data.S),
    let lg := fun a => Function.invFun v (complexPointEmbedding W F a)
    ((∀ i k a b, algebraMap F ℂ ((κ i k ⟨sec i k a + sec i k b - sec i k (a+b), by
        change pr i k _ = 0
        rw [map_sub,map_add,hsec,hsec,hsec,sub_self]⟩).toMul : F) =
        sigmaMultiply chart.S (lg (φ₁ a)) (lg (φ₁ b)) (lg (φ₁ (mark i k)))) ∧
      (∀ x, (basis x).1 = coordinateKilledBy N I β₁ (torsionProjection N bases x)) ∧ chain) →
    (∀ i, complexPointEmbedding W F (φ₁ (base i Q)) = v (z i / N)) →
    (∀ i j, v (chart.q (.inl i) j) = complexPointEmbedding W F (φ₁ (mark i j))) →
    (∀ i j, (gridAffineX W (φ₁ (mark i j)))⁻¹ = algebraMap ℚ F (z₀ j.val)) →
    periodic →
    ∀ {goal : Prop},
    ((∀ z : killedBy N Z, ∀ i, base i z.val = (β₁.symm ((basis z).1 i)).val) →
      (∀ i k a b, algebraMap F ℂ ((κ i k ⟨sec i k a + sec i k b - sec i k (a+b), by
        change pr i k _ = 0
        rw [map_sub,map_add,hsec,hsec,hsec,sub_self]⟩).toMul : F) =
        sigmaMultiply data.S (log' (φ₁ a)) (log' (φ₁ b)) (log' (φ₁ (mark i k)))) →
    (∀ i, read (base i Q) = betti.exp (z i / N)) →
    (∀ i j, betti.exp (chart.q (.inl i) j) = read (mark i j)) →
    (∀ i j, (gridAffineX W (φ₁ (mark i j)))⁻¹ = algebraMap ℚ F (z₀ j.val)) →
    chain → periodic → goal) → goal := by
  intro N R F Z fieldF numF algF finF algC towerC grpZ algD towerD galD towerFD A₁ act actB nz
  intro idx place placeMax lies maxP P₀ basis β₁ base ell φ₁ cast₁ pv
  intro T grpT pr κ sec hsec lift mark cast u log' Q hQ root read W Ω τ vec tor bases ok₀ u₀ tor₀
  intro chain periodic v hv hS lg run hq hp hz per goal finish
  have transport (y : A₁) : cast (read y) = complexPointEmbedding W F (φ₁ y) := by
    change bettiPointCast (bettiComplexEq (markedShort g₂ g₃) F D)
      (complexPointEmbedding (markedShort g₂ g₃) D (b₁ (towerPoints K F D M₁.A.variety y))) = _
    rw [← bettiComplexPoint (L:=D) (y:=φ₁ y), cast₁]
  refine finish ?_ ?_ ?_ ?_ hz run.2.2 per
  · intro x i
    have eq := congrArg (coordinateKilledBy N I β₁).symm (run.2.1 x)
    rw [AddEquiv.symm_apply_apply] at eq
    exact congrArg (fun y : killedBy N (I → A₁) => y.val i) eq.symm
  · have hlg : lg = log' := by unfold lg log'; rw [hv]
    intro i k a b
    rw [← hS, ← hlg]
    exact run.1 i k a b
  · intro i
    apply cast.injective
    exact (transport _).trans ((hq i).trans (congrArg (fun f : ℂ →+ Point ((W.baseChange F).baseChange ℂ) => f (z i / N)) hv))
  · intro i j
    apply cast.injective
    rw [hv] at hp
    exact (hp i j).trans (transport _).symm
#print axioms rankArchGeneratedRowGround
end Q484.JointCrystal
