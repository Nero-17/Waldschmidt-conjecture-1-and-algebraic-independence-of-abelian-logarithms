import Q484.HeightFull.ChosenTowerActualHB
import Q484.SignedFull.DirectPsiManyCoord
import Q484.HeightFull.ChosenTowerLocalRows
import Q484.HeightFull.ChosenTowerHBFamily
import Q484.HeightFull.ChosenTowerShiftMove
import Q484.HeightComplex.RankArchDiskLongJet



namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Crystal Q484.Height Q484.Height.MarkedUnit Q484.HeightGrid Q484.HeightDisk PowerSeries
open Q484.Main Q484.HeightComplex Q484.CrystalFull
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency true
open Q484.JointCrystal Q484.JointCrystal.ManyNodeVectorModel Q484.Height.ComplexFactor Q484.Height.SigmaPeriods
variable {K F L G : Type} [Field K] [NumberField K] [Algebra K ℂ] [NormedField F] [NumberField F]
  [Algebra K F]  [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L] [AddCommGroup G] (M : ManyNodeVectorModel K)
local notation "B" => M.A.pointsOver F

open Q484.Scales Q484.Signed Q484.Signed.Direct Q484.Readout Q484.Division Q484.Upper Q484.FourierCut
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
local notation "J" => PairIndex I
local notation "Cent" => (PairIndex I → ZMod N)
set_option autoImplicit false
set_option pp.proofs false
theorem chosenTowerRowsHB (g₂ g₃ : K) (model : MarkedArchClassical M.E M.e M.s M.c g₂)
    (φ : B ≃+ ((markedShort g₂ g₃).baseChange F).Point)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
    (τ : F →ₐ[K] ℂ) (deg : M.E.degree = 1)
    (Q : G) (π : I → G →+ B)
    (coords : killedBy N B ≃+ ZMod N × ZMod N)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    (hbetti : ∀ a i, π i (basis.symm a).val = (coords.symm (a.1 i)).val)
    (R : ↥(AddSubgroup.zmultiples Q ⊔ killedBy N G))
    (h : I → ↥(AddSubgroup.zmultiples Q ⊔ killedBy N G) →+ M.E.ambientPoints F)
    (proj : ∀ i r, M.E.project _ (h i r) = π i r.val)
    (base : G →+ (I → B)) (pv : G →+ (I → M.E.ambientPoints F))
    (hbase : ∀ i x, base x i = π i x) (agree : ∀ i x, h i x = pv x.val i)
    (hQ : N • Q = R.val) (free : ∀ i (m : ℤ), m • π i R.val = 0 → m = 0)
    (killV : ∀ i x, N • x = 0 → π i x.val = 0 → h i x = 0)
    (l₁ l₂ : K)
    (image : Set.range M.e = ↑(vectorCubicSet l₁ l₂))
    (σ : F →+* L)
    (prime : ℕ) [hp : Fact prime.Prime] [NormedAlgebra ℚ_[prime] L]
    (M₀ : WeierstrassCurve F) [M₀.IsElliptic] [((markedShort g₂ g₃).baseChange F).IsElliptic] [(M₀.map σ).IsElliptic] (W Z : PowerSeries L)
    (h1 : ‖(M₀.map σ).a₁‖ ≤ 1) (h2 : ‖(M₀.map σ).a₂‖ ≤ 1) (h3 : ‖(M₀.map σ).a₃‖ ≤ 1)
    (h4 : ‖(M₀.map σ).a₄‖ ≤ 1) (h6 : ‖(M₀.map σ).a₆‖ ≤ 1)
    (hw : LongWEquation (M₀.map σ) W)
    (hflow : derivative (PowerSeries.X*Z) = PowerSeries.subst (PowerSeries.X*Z) (longField (M₀.map σ) W))
    (hg₂ : σ (algebraMap K F g₂) = (M₀.map σ).c₄/12)
    (z t : I → L)
    (hz : ∀ i, ‖z i‖ ≤ ((prime:ℝ)^6)⁻¹) (ht : ∀ i, ‖t i‖ ≤ ((prime:ℝ)^6)⁻¹)
    (H : AddSubgroup (M₀.map σ).toAffine.Point) (e : parameterDisk prime L ≃+ H)
    (he : ∀ q : parameterDisk prime L, (e q).val = longGroupPoint (M₀.map σ) W Z q.val)
    (r4 : ((markedShort g₂ g₃).baseChange F).a₄ = -M₀.c₄/48)
    (r6 : ((markedShort g₂ g₃).baseChange F).a₆ = -M₀.c₆/864)
    (s4 : σ ((markedShort g₂ g₃).baseChange F).a₄ = -(M₀.map σ).c₄/48)
    (s6 : σ ((markedShort g₂ g₃).baseChange F).a₆ = -(M₀.map σ).c₆/864)
    (ez : ∀ i, rankArchDiskLong ((markedShort g₂ g₃).baseChange F) σ (M₀.map σ) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) s4 s6 (φ (π i R.val)) = (e ⟨z i,hz i⟩).val)
    (value : ∀ i, σ (rankArchTorusSectionBeta M.E M.e M.s M.c M.k (h i R)) = t i - longL (M₀.map σ) W Z (z i))
    (pos : 0 < N) (cop : ¬ prime ∣ N)
    (b₀ : M₀.toAffine.Point → F)
    (law₀ : JetModelSlopeLaw M₀ M₀ (AddEquiv.refl (killedBy N M₀.toAffine.Point)) b₀)
    (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (perm : Fin d ≃ Col I J) 
    (n : ℕ) (params : MarkParam I J → L)
    (hparams : ∀ j, ‖params (.inl j)‖ ≤ ((prime:ℝ)^39)⁻¹)
    (hz₀ : ∀ i, params (.inl (.inl (i,0))) = z i)
    (ht₀ : ∀ i, params (.inl (.inl (i,1))) = t i) :
    let D₀ := (markedShort g₂ g₃).baseChange F
    let d1 : D₀.a₁ = 0 := map_zero (algebraMap K F)
    let d2 : D₀.a₂ = 0 := map_zero (algebraMap K F)
    let d3 : D₀.a₃ = 0 := map_zero (algebraMap K F)
    let P := rankArchDiskLong D₀ σ (M₀.map σ) d1 d2 d3 s4 s6
    let inc := P.comp φ.toAddMonoidHom
    let θ := φ.trans (gridModelEquiv M₀.toAffine D₀ d1 d2 d3 r4 r6).symm
    let eqv := centerRestrict N (gridModelEquiv M₀.toAffine D₀ d1 d2 d3 r4 r6)
    let coordinates := psiManyCoord D₀ M₀ eqv (b₀ ∘ (gridModelEquiv M₀.toAffine D₀ d1 d2 d3 r4 r6).symm) ∘ φ
    let hQn : N • (n • Q) = n • R.val := by rw [smul_comm N n,hQ]
    let vec := ManyNodeVectorModel.vector M M coords coords pv
    let values := manyNodeDoubleRows (n • R.val) (n • Q) hQn basis coords coords perm
      (rawWindowMoving (markedShort g₂ g₃) base φ vec)
    ∀ (a w : Multiplicative (Fin d → ZMod N)),
    (columnSplit I N (w.toAdd ∘ perm.symm)).1.1 = (columnSplit I N (a.toAdd ∘ perm.symm)).1.1 →
    let root₁ := fun u => ((root u).val.toMul : F)
    let β := fun _ : PsiAxis I => coords
    let x₀ := chosenManyGeneratorPoint perm β (fun _ => coordinates) root₁ w
    let shift := chosenShiftBase x₀ σ n params
    let T := fun i : I => chosenManyGeneratorBase β (w.toAdd ∘ perm.symm) (.inl i)
    let U₀ := AddSubgroup.zmultiples Q ⊔ killedBy N G
    let point : U₀ := ⟨orbitMarkedPoint (n • Q) basis (a.toAdd ∘ perm.symm),rankArchOrbitMem n Q basis _⟩
    (∀ i, rankArchTorusRow (π i) (H.comap inc) point.val =
      QuotientAddGroup.mk' (H.comap inc) (T i)) →
    (∀ i, T i ≠ 0) →
    ∀ i, σ (values a.toAdd i 2) = σ (coordinates (T i) 0) + shift i 1 -
      longL (M₀.map σ) W Z (shift i 0) -
      longDiskSlope (M₀.map σ) (jetPointMap M₀ σ (jetLabelPoint eqv (φ (T i))))
        (longGroupPoint (M₀.map σ) W Z (shift i 0)) := by
  intro D₀ d1 d2 d3 P inc θ eqv coordinates hQn vec values a w scalar root₁ β x₀ shift T U₀ point hs hn
  have read := chosenTowerLocalRows M (markedShort g₂ g₃) φ base pv n R.val Q hQn basis coords perm a.toAdd
    h (fun i x => (proj i x).trans (hbase i x.val).symm) agree (RingHom.id F) (values a.toAdd) (fun _ _ => rfl)
  have hcoord (i : I) : coordinates (T i) 0 = b₀ (θ (T i)) := by
    simp only [coordinates,Function.comp_apply,psiManyCoord,if_neg ((map_ne_zero_iff φ φ.injective).mpr (hn i))] <;> rfl
  exact chosenTowerActualHB M.E M.e M.s M.c g₂ g₃ model φ compat τ M.k deg M.hc M.hs Q π coords basis
    hbetti R h proj hQ free killV M.he l₁ l₂ image σ prime M₀ W Z h1 h2 h3 h4 h6 hw hflow hg₂ z t hz ht
    H e he r4 r6 s4 s6 ez value pos cop b₀ law₀ root perm coordinates n params values hparams hz₀ ht₀
    a w scalar hs hn hcoord read.2.2
#print axioms chosenTowerRowsHB
end Q484.HeightFull
