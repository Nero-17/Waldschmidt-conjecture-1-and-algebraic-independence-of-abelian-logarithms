import Q484.HeightFull.ChosenTowerHBFamily
import Q484.HeightFull.ChosenTowerActualGeom
import Q484.HeightFull.ChosenTowerAssembleCompat
import Q484.HeightFull.RankArchGeneratedGeom
import Q484.HeightFull.RankArchGeneratedLaws
import Q484.HeightFull.RankStopTowerAssemble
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
variable {K F L G : Type} [Field K] [NumberField K] [Algebra K ℂ] [NormedField F] [NumberField F]
  [Algebra K F]  [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L] [AddCommGroup G] {A₀ : AbelianVariety K}
local notation "B" => A₀.pointsOver F

open Q484.Scales Q484.Signed Q484.Signed.Direct Q484.Readout Q484.Division Q484.Upper Q484.FourierCut
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
local notation "J" => PairIndex I
local notation "Cent" => (PairIndex I → ZMod N)
set_option autoImplicit false
set_option pp.proofs false
theorem chosenTowerActualHB (E : VectorExtension A₀)
    (e₀ : A₀.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e₀]
    (s₀ : ∀ i, standardObject A₀ e₀ i ⟶ E.total)
    (c g₂ g₃ : K) (model : MarkedArchClassical E e₀ s₀ c g₂)
    (φ : B ≃+ ((markedShort g₂ g₃).baseChange F).Point)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e₀ ⁻¹ᵁ U K 2, pivotRatios e₀ 2 z hy = ![x,y,1])
    (τ : F →ₐ[K] ℂ) (k : Fin E.degree) (deg : E.degree = 1) (hc : c ≠ 0)
    (hs₀ : ∀ i, s₀ i ≫ E.projection = standardMap A₀ e₀ i)
    (Q : G) (π : I → G →+ B)
    (coords : killedBy N B ≃+ ZMod N × ZMod N)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    (hbetti : ∀ a i, π i (basis.symm a).val = (coords.symm (a.1 i)).val)
    (R : ↥(AddSubgroup.zmultiples Q ⊔ killedBy N G))
    (h : I → ↥(AddSubgroup.zmultiples Q ⊔ killedBy N G) →+ E.ambientPoints F)
    (proj : ∀ i r, E.project _ (h i r) = π i r.val)
    (hQ : N • Q = R.val) (free : ∀ i (m : ℤ), m • π i R.val = 0 → m = 0)
    (killV : ∀ i x, N • x = 0 → π i x.val = 0 → h i x = 0)
    (he₀ : e₀ ≫ projection (Fin 3) K = A₀.variety.hom) (l₁ l₂ : K)
    (image : Set.range e₀ = ↑(vectorCubicSet l₁ l₂))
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
    (value : ∀ i, σ (rankArchTorusSectionBeta E e₀ s₀ c k (h i R)) = t i - longL (M₀.map σ) W Z (z i))
    (pos : 0 < N) (cop : ¬ prime ∣ N)
    (b₀ : M₀.toAffine.Point → F)
    (law₀ : JetModelSlopeLaw M₀ M₀ (AddEquiv.refl (killedBy N M₀.toAffine.Point)) b₀)
    (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (perm : Fin d ≃ Col I J) (coordinates : B → Fin 3 → F)
    (n : ℕ) (params : MarkParam I J → L)
    (values : (Fin d → ZMod N) → I → Fin 3 → F)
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
    (∀ i, coordinates (T i) 0 = b₀ (θ (T i))) →
    (∀ i, values a.toAdd i 2 = rankArchTorusSectionBeta E e₀ s₀ c k (h i point)) →
    ∀ i, σ (values a.toAdd i 2) = σ (coordinates (T i) 0) + shift i 1 -
      longL (M₀.map σ) W Z (shift i 0) -
      longDiskSlope (M₀.map σ) (jetPointMap M₀ σ (jetLabelPoint eqv (φ (T i))))
        (longGroupPoint (M₀.map σ) W Z (shift i 0)) := by
  intro D₀ d1 d2 d3 P inc θ eqv a w scalar root₁ β x₀ shift T U₀ point hs hn hc₀ hv i
  letI : Algebra F ℂ := τ.toRingHom.toAlgebra
  let t₀ := (columnSplit I N (w.toAdd ∘ perm.symm)).1.1.val
  let v := basis.symm (columnSplit I N (w.toAdd ∘ perm.symm)).1.2
  let A₁ : U₀ := ⟨v.val,(show killedBy N G ≤ U₀ from le_sup_right) v.property⟩
  have ha : N • A₁ = 0 := Subtype.ext v.property
  have hπ : π i A₁.val = T i := hbetti _ i
  have hY : N • point = (n*t₀) • R := by
    unfold t₀
    rw [scalar]
    exact chosenTowerHBDiv n Q basis _ R hQ.symm
  have hY' : N • point.val = t₀ • (n • R.val) := by
    rw [smul_comm t₀ n,← mul_smul]
    exact congrArg Subtype.val hY
  have hshift := chosenTowerLocalBase prime cop perm coords coordinates root₁ σ n params hparams w
  have hq : ‖shift i 0‖ ≤ ((prime:ℝ)^6)⁻¹ := hshift.1 i 0
  have hq' : shift i 0 = (n:L)*((t₀:L)/(N:L))*z i := (hshift.2.1 i 0).trans (by rw [hz₀])
  have ht' : shift i 1 = (n:L)*((t₀:L)/(N:L))*t i := (hshift.2.1 i 1).trans (by rw [ht₀])
  have hR : inc (π i R.val) = longGroupPoint (M₀.map σ) W Z (z i) :=
    (ez i).trans (he ⟨z i,hz i⟩)
  have hT : N • T i = 0 := chosenManyGeneratorKilled β (w.toAdd ∘ perm.symm) (.inl i)
  have move := chosenTowerDiskMove prime (M₀.map σ) W Z H e he inc (π i) R.val point.val (T i)
    n t₀ hT hY' (hs i) (z i) (shift i 0) (hz i) hq hR hq'
  have nz : θ (π i A₁.val) ≠ 0 := (map_ne_zero_iff θ θ.injective).mpr (hπ.trans_ne (hn i))
  have label := rankArchGeneratedBeta E e₀ s₀ c k M₀.toAffine D₀ d1 d2 d3 r4 r6 φ compat g₂ model τ
    deg hc hs₀ he₀ l₁ l₂ image coords b₀ law₀ U₀ π i (h i) (proj i) A₁ ha nz
  have label' : rankArchTorusSectionBeta E e₀ s₀ c k (h i A₁) = coordinates (T i) 0 :=
    label.trans ((congrArg (fun u => b₀ (θ u)) hπ).trans (hc₀ i).symm)
  obtain ⟨inj,hx,hy⟩ := rankArchDiskLong_spec D₀ σ (M₀.map σ) d1 d2 d3 s4 s6
  have hV : inc (T i) = jetPointMap M₀ σ (jetLabelPoint eqv (φ (T i))) := by
    rw [jetLabelPoint_val eqv _ (by rw [← map_nsmul,hT,map_zero])]
    exact rankArchDiskLongJet M₀ D₀ σ d1 d2 d3 r4 r6 s4 s6 _
  rw [← hV]
  exact chosenTowerLocalHBMove E e₀ s₀ c g₂ g₃ model φ.toAddMonoidHom φ.injective compat τ k deg hc hs₀
    pos (π i) R.val Q hQ (free i) (h i) (proj i) (killV i)
    (rankMilneAffineOutside e₀ he₀ l₁ l₂ image D₀ φ compat) prime cop σ (M₀.map σ) inc
    (inj.comp φ.injective) hg₂ (fun u hu => hx _ ((map_ne_zero_iff φ φ.injective).mpr hu))
    (fun u hu => hy _ ((map_ne_zero_iff φ φ.injective).mpr hu))
    W Z h1 h2 h3 h4 h6 hw hflow H e he A₁ point R n t₀ ha hY (shift i 0) (z i) (t i)
    (shift i 1) hq (hz i) (ht i) (inc (T i)) _ _ (congrArg inc hπ) move hR (value i) label'
    (hv i).symm ht'
#print axioms chosenTowerActualHB
end Q484.HeightFull
