import Q484.HeightFull.ChosenTowerRowGeom
import Q484.HeightFull.ChosenTowerGeomCoord
import Q484.HeightFull.ChosenTowerBaseCoordShort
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
open Q484.JointCrystal Q484.Height.ComplexFactor Q484.Height.SigmaPeriods

open Q484.Scales Q484.Signed Q484.Signed.Direct Q484.Readout Q484.Division Q484.Upper Q484.FourierCut
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
local notation "J" => PairIndex I
local notation "Cent" => (PairIndex I → ZMod N)
set_option autoImplicit false
set_option pp.proofs false
theorem chosenTowerWindowGeom (V : ManyNodeVectorModel K)
    (g₂ g₃ : K) (model : MarkedArchClassical V.E V.e V.s V.c g₂)
    [IsClosedImmersion V.e]
    (φ : V.A.pointsOver F ≃+ ((markedShort g₂ g₃).baseChange F).Point)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ V.e ⁻¹ᵁ U K 2, pivotRatios V.e 2 z hy = ![x,y,1])
    (τ : F →ₐ[K] ℂ) (deg : V.E.degree = 1) (hc : V.c ≠ 0)
    (hs₀ : ∀ i, V.s i ≫ V.E.projection = standardMap V.A V.e i)
    (Q : G) (base : G →+ (I → V.A.pointsOver F)) (pv : G →+ (I → V.E.ambientPoints F))
    (coords : killedBy N (V.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    (hbetti : ∀ a i, base (basis.symm a).val i = (coords.symm (a.1 i)).val)
    (R : ↥(AddSubgroup.zmultiples Q ⊔ killedBy N G))
    (h : I → ↥(AddSubgroup.zmultiples Q ⊔ killedBy N G) →+ V.E.ambientPoints F)
    (agree : ∀ i x, h i x = pv x.val i)
    (proj : ∀ i r, V.E.project _ (h i r) = base r.val i)
    (hQ : N • Q = R.val) (free : ∀ i (m : ℤ), m • base R.val i = 0 → m = 0)
    (killV : ∀ i x, N • x = 0 → base x.val i = 0 → h i x = 0)
    (he₀ : V.e ≫ projection (Fin 3) K = V.A.variety.hom) (l₁ l₂ : K)
    (image : Set.range V.e = ↑(vectorCubicSet l₁ l₂))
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
    (ez : ∀ i, rankArchDiskLong ((markedShort g₂ g₃).baseChange F) σ (M₀.map σ) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) s4 s6 (φ (base R.val i)) = (e ⟨z i,hz i⟩).val)
    (value : ∀ i, σ (rankArchTorusSectionBeta V.E V.e V.s V.c V.k (h i R)) = t i - longL (M₀.map σ) W Z (z i))
    (pos : 0 < N) (cop : ¬ prime ∣ N)
    (b₀ : M₀.toAffine.Point → F)
    (law₀ : JetModelSlopeLaw M₀ M₀ (AddEquiv.refl (killedBy N M₀.toAffine.Point)) b₀)
    (root : ZMod N ≃+ killedBy N (Additive Fˣ))
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (perm : Fin d ≃ Col I J)
    (n : ℕ) (params : MarkParam I J → L)
    (hparams : ∀ j, ‖params (.inl j)‖ ≤ ((prime:ℝ)^39)⁻¹)
    (hz₀ : ∀ i, params (.inl (.inl (i,0))) = z i)
    (ht₀ : ∀ i, params (.inl (.inl (i,1))) = t i)
    (hβ : ∀ i, σ (rankArchTorusSectionBeta V.E V.e V.s V.c V.k (h i R)) = t i - params (.inr i))
    (nz₁ : ∀ i, z i ≠ 0) (hR : ∀ i, φ (base R.val i) ≠ 0)
    (hg₃ : σ (algebraMap K F g₃) = (M₀.map σ).c₆/216)
    (Λ : PeriodPair) (disc : SlopeDisc model.S model.U₀ Λ.weierstrassP Λ.derivWeierstrassP model.ζ ⊤)
    (simple : ∀ w, model.S w = 0 → deriv model.S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, model.S w = 0)
    (dz : ∀ w, model.S w ≠ 0 → HasDerivAt model.ζ (-Λ.weierstrassP w) w)
    (hf₂ : algebraMap K ℂ g₂ = Λ.g₂) (hf₃ : algebraMap K ℂ g₃ = Λ.g₃)
    (u : ℂ →+ (((markedShort g₂ g₃).baseChange F).map τ.toRingHom).Point)
    (aff : ∀ w, model.S w ≠ 0 → ∃ he, u w = WeierstrassCurve.Affine.Point.some (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (zeroes : ∀ w, model.S w = 0 → u w = 0) (onto : Function.Surjective u)
    (series : PowerSeries F) (c₁ t₁ : I → F)
    (hc₁ : ∀ i, c₁ i = (markedX (φ (base R.val i)))⁻¹)
    (ht₁ : ∀ i, t₁ i = markedY (φ (base R.val i)))
    (ok : (Fin d → ZMod N) → Prop)
    (lg : ((markedShort g₂ g₃).baseChange F).Point → ℂ)
    (data : MarkedArchSigmaData τ.toRingHom (algebraMap K F g₂) (fun b : ((markedShort g₂ g₃).baseChange F).Point => markedX b) (fun b => markedY b) model.S lg)
    (ex : data.X = Λ.weierstrassP) (ey : data.Y = Λ.derivWeierstrassP) :
    let π := fun i => (Pi.evalAddMonoidHom _ i).comp base
    let vec := ManyNodeVectorModel.vector V V coords coords pv
    let values := manyNodeDoubleRows (n • R.val) (n • Q) (show N • (n • Q) = n • R.val by rw [smul_comm,hQ])
      basis coords coords perm (rawWindowMoving (markedShort g₂ g₃) base φ vec)
    let W₁ := fun j : J => fun v : V.E.ambientPoints F =>
      hValue (initialH (longX W⁻¹ Z (M₀.map σ).b₂) (σ (markedX (φ (V.E.project _ v)))) (σ (markedY (φ (V.E.project _ v))))
        (σ (rankArchTorusSectionBeta V.E V.e V.s V.c V.k v)) (σ (algebraMap K F g₂))) (z j.val.2)
    let actual := fun j : J => fun a : Fin d → ZMod N =>
      W₁ j (h j.val.1 ⟨orbitMarkedPoint (n • Q) basis (a ∘ perm.symm),rankArchOrbitMem n Q basis _⟩)
    let D₀ := (markedShort g₂ g₃).baseChange F
    let d1 : D₀.a₁ = 0 := map_zero (algebraMap K F)
    let d2 : D₀.a₂ = 0 := map_zero (algebraMap K F)
    let d3 : D₀.a₃ = 0 := map_zero (algebraMap K F)
    let P := rankArchDiskLong D₀ σ (M₀.map σ) d1 d2 d3 s4 s6
    let inc := P.comp φ.toAddMonoidHom
    let χ := gridModelEquiv M₀.toAffine D₀ d1 d2 d3 r4 r6
    let coordinates := psiManyCoord D₀ M₀ (centerRestrict N χ) (b₀ ∘ χ.symm) ∘ φ
    let point := fun a : Fin d → ZMod N => orbitMarkedPoint (n • Q) basis (a ∘ perm.symm)
    let proj₁ := fun i a => rankArchTorusRow (π i) (H.comap inc) (point a)
    (∀ a, ok a → ∀ j : J, proj₁ j.val.1 a ≠ 0) →
    rankArchGeneratedGeom prime perm coords (chosenTowerBaseCoord V.E V.e V.s V.c V.k coords) root σ n params (algebraMap K F g₂) series c₁ t₁ ok values
      (longX W⁻¹ Z (M₀.map σ).b₂) (H.comap inc) proj₁ actual := by
  intro π vec values W₁ actual D₀ d1 d2 d3 P inc χ coordinates point proj₁ nz
  have htors := chosenTowerBaseCoordShort V.E V.e V.s V.c V.k M₀.toAffine D₀ d1 d2 d3 r4 r6 φ compat
    g₂ model τ deg hc hs₀ he₀ l₁ l₂ image coords b₀ law₀
  refine rankArchGeneratedGeomCoord prime perm coords coordinates (chosenTowerBaseCoord V.E V.e V.s V.c V.k coords)
    root σ n params (algebraMap K F g₂) series c₁ t₁ ok values (longX W⁻¹ Z (M₀.map σ).b₂)
    (H.comap inc) proj₁ actual htors ?_
  exact chosenTowerRowGeom V g₂ g₃ model φ compat τ deg hc hs₀ Q base pv coords basis hbetti R h agree proj
    hQ free killV he₀ l₁ l₂ image σ prime M₀ W Z h1 h2 h3 h4 h6 hw hflow hg₂ z t hz ht H e he r4 r6 s4 s6
    ez value pos cop b₀ law₀ root perm n params hparams hz₀ ht₀ hβ nz₁ hR hg₃ Λ disc simple zero dz hf₂ hf₃
    u aff zeroes onto series c₁ t₁ hc₁ ht₁ ok lg data ex ey nz
#print axioms chosenTowerWindowGeom
end Q484.HeightFull
