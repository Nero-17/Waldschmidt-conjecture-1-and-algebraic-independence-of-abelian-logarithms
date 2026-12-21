import Q484.HeightFull.ChosenTowerActualShort
import Q484.HeightFull.ChosenTowerActualHB
import Q484.HeightFull.ChosenTowerLocalGenerated
import Q484.HeightFull.ChosenTowerSlopeShort
import Q484.HeightFull.ChosenTowerLocalSlope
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
theorem chosenTowerGeneratedGeom (E : VectorExtension A₀)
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
    (perm : Fin d ≃ Col I J)
    (n : ℕ) (params : MarkParam I J → L)
    (values : (Fin d → ZMod N) → I → Fin 3 → F)
    (hparams : ∀ j, ‖params (.inl j)‖ ≤ ((prime:ℝ)^39)⁻¹)
    (hz₀ : ∀ i, params (.inl (.inl (i,0))) = z i)
    (ht₀ : ∀ i, params (.inl (.inl (i,1))) = t i)
    (hβ : ∀ i, σ (rankArchTorusSectionBeta E e₀ s₀ c k (h i R)) = t i - params (.inr i))
    (nz₁ : ∀ i, z i ≠ 0) (hR : ∀ i, φ (π i R.val) ≠ 0)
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
    (hc₁ : ∀ i, c₁ i = (markedX (φ (π i R.val)))⁻¹)
    (ht₁ : ∀ i, t₁ i = markedY (φ (π i R.val)))
    (ok : (Fin d → ZMod N) → Prop) (actual : J → (Fin d → ZMod N) → L)
    (hv : ∀ a, ok a → ∀ j : J, actual j a =
      hValue (initialH (longX W⁻¹ Z (M₀.map σ).b₂) (σ (values a j.val.1 0)) (σ (values a j.val.1 1))
        (σ (values a j.val.1 2)) (σ (algebraMap K F g₂))) (params (.inl (.inl (j.val.2,0))))) :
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
    (∀ a, ok a →
      (∀ i, ∃ w, model.S w ≠ 0 ∧ τ (values a i 0) = Λ.weierstrassP w ∧ τ (values a i 1) = Λ.derivWeierstrassP w) ∧
      let Y := fun i => inc (π i (point a))
      let C := M₀.map σ
      (∀ i, σ (values a i 0) = affineCoords C.toAffine (Y i) false + C.b₂/12) ∧
      (∀ i, σ (values a i 1) = 2*affineCoords C.toAffine (Y i) true +
        C.a₁*affineCoords C.toAffine (Y i) false + C.a₃) ∧
      (∀ i, values a i 2 = rankArchTorusSectionBeta E e₀ s₀ c k
        (h i ⟨point a, rankArchOrbitMem n Q basis _⟩))) →
    rankArchGeneratedGeom prime perm coords coordinates root σ n params (algebraMap K F g₂) series c₁ t₁ ok values
      (longX W⁻¹ Z (M₀.map σ).b₂) (H.comap inc) proj₁ actual := by
  intro D₀ d1 d2 d3 P inc χ coordinates point proj₁ nz data
  have card : Nat.card (killedBy N D₀.Point) = N^2 := by
    rw [Nat.card_congr ((centerRestrict N φ).symm.trans coords).toEquiv, Nat.card_prod,
      Nat.card_eq_fintype_card, ZMod.card, pow_two]
  have sl := chosenTowerLocalSlopePsi D₀ M₀ (centerRestrict N χ) φ (b₀ ∘ χ.symm)
    (chosenTowerSlopeShort D₀ M₀ χ b₀ law₀)
  have loc := chosenTowerLocalGenerated prime D₀ σ (M₀.map σ) W Z d1 d2 d3 s4 s6
    (fun i => φ (π i R.val)) z t hz nz₁ hR H e he ez (fun i => rankArchTorusSectionBeta E e₀ s₀ c k (h i R))
    value params hz₀ hβ c₁ t₁ hc₁ ht₁
  refine chosenTowerActualShort D₀ M₀ d1 d2 d3 r4 r6 (b₀ ∘ χ.symm) (centerRestrict N χ) rfl φ coordinates sl
    prime τ.toRingHom σ (algebraMap K F g₂) (algebraMap K F g₃) Λ disc simple zero dz
    ((τ.commutes g₂).trans hf₂) ((τ.commutes g₃).trans hf₃) pos cop card perm coords root n params hparams
    R.val Q hQ basis π W Z H e he inc s4 s6 rfl (fun _ => rfl) ?_ h1 h2 h3 h4 h6 hw hflow hg₂ hg₃
    (D₀.map τ.toRingHom) u aff (by rw [show (D₀.map τ.toRingHom).a₁ = τ D₀.a₁ from rfl,d1,map_zero])
    (by rw [show (D₀.map τ.toRingHom).a₂ = τ D₀.a₂ from rfl,d2,map_zero])
    (by rw [show (D₀.map τ.toRingHom).a₃ = τ D₀.a₃ from rfl,d3,map_zero])
    c₁ t₁ loc series ok values actual hv u aff zeroes onto nz ?_
  · intro i
    rw [hz₀]
    exact (ez i).trans (he _)
  intro a w ha scalar root₁ vals β x₀ shift T point₀ Y hs
  obtain ⟨ar,hx,hy,hb⟩ := data _ ha
  refine ⟨ar,hx,hy,?_⟩
  have hn (i : I) : T i ≠ 0 := by
    intro hT
    exact nz _ ha ⟨(i,i),le_rfl⟩ ((hs i).trans ((congrArg (QuotientAddGroup.mk' _) hT).trans (map_zero _)))
  refine chosenTowerActualHB E e₀ s₀ c g₂ g₃ model φ compat τ k deg hc hs₀ Q π coords basis hbetti R h proj
    hQ free killV he₀ l₁ l₂ image σ prime M₀ W Z h1 h2 h3 h4 h6 hw hflow hg₂ z t hz ht H e he r4 r6 s4 s6
    ez value pos cop b₀ law₀ root perm coordinates n params values hparams hz₀ ht₀ a w scalar hs hn ?_ hb
  intro i
  have ne : φ (T i) ≠ 0 := fun heq => hn i (φ.injective (heq.trans (map_zero _).symm))
  change psiManyCoord D₀ M₀ (centerRestrict N χ) (b₀ ∘ χ.symm) (φ (T i)) 0 = b₀ (χ.symm (φ (T i)))
  rw [psiManyCoord,if_neg ne]
  rfl
#print axioms chosenTowerGeneratedGeom
end Q484.HeightFull
