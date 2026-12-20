import Q484.HeightFull.ChosenTowerLocalHBMove
import Q484.HeightFull.ChosenTowerHBDiv
import Q484.HeightFull.RankArchGeneratedFamily
import Q484.HeightFull.RankArchGeneratedBeta
import Q484.HeightFull.RankMilneAffineOutside
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open WeierstrassCurve.Affine Q484.Crystal Q484.Height Q484.Height.MarkedUnit
open Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F]
    [Algebra L ℂ] {A : AbelianVariety L}

attribute [local instance] sectionAlgebra
open Q484.HeightDisk PowerSeries
open Q484.Upper Q484.FourierCut Q484.Main Q484.CrystalFull
theorem chosenTowerHBFamily [DecidableEq F] (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (c g₂ g₃ : L) (model : MarkedArchClassical E e s c g₂)
    (aff : A.pointsOver F ≃+ Point ((markedShort g₂ g₃).baseChange F))

    (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
    (τ : F →ₐ[L] ℂ) (k : Fin E.degree) (deg : E.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (he₀ : e ≫ projection (Fin 3) L = A.variety.hom) (a₀ b₀ : L)
    (image : Set.range e = ↑(vectorCubicSet a₀ b₀))
    {I G : Type} [LinearOrder I] [AddCommGroup G] {N : ℕ} [NeZero N]
    (π : I → G →+ A.pointsOver F) (R Q : G) (hQ : N • Q = R) (b : I → F)
    (free : ∀ i (m : ℤ), m • π i R = 0 → m = 0) :
    let U := AddSubgroup.zmultiples Q ⊔ killedBy N G
    ∃ (h : I → U →+ E.ambientPoints F) (r₀ : U), r₀.val = R ∧
      (∀ i x, E.project _ (h i x) = π i x.val) ∧
      (∀ i, rankArchTorusSectionBeta E e s c k (h i r₀) = b i) ∧
      (∀ i (x : U), ∃ m : ℤ, N • h i x = m • h i r₀ ∧ N • x.val = m • R) ∧
      (∀ i (x : U), N • x = 0 → π i x.val = 0 → h i x = 0) ∧
    let D := (markedShort g₂ g₃).baseChange F
    ∀ (M₀ : WeierstrassCurve.Affine F) [M₀.IsElliptic] [D.IsElliptic]
      (d1 : D.a₁ = 0) (d2 : D.a₂ = 0) (d3 : D.a₃ = 0)
      (d4 : D.a₄ = -M₀.c₄/48) (d6 : D.a₆ = -M₀.c₆/864)
      (coords : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)
      (B : M₀.Point → F) (law : JetModelSlopeLaw M₀ M₀ (AddEquiv.refl (killedBy N M₀.Point)) B)
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] (cop : ¬ p ∣ N)
    (σ : F →+* K) (M : WeierstrassCurve K) [M.IsElliptic]
    (P : A.pointsOver F →+ M.toAffine.Point) (hi : Function.Injective P)
    (hg₂ : σ (algebraMap L F g₂) = M.c₄/12)
    (hx : ∀ u, u ≠ 0 → σ (markedX (aff u)) = affineCoords M.toAffine (P u) false + M.b₂/12)
    (hy : ∀ u, u ≠ 0 → σ (markedY (aff u)) = 2*affineCoords M.toAffine (P u) true +
      M.a₁*affineCoords M.toAffine (P u) false + M.a₃)
    (W T : PowerSeries K)
    (h1 : ‖M.a₁‖ ≤ 1) (h2 : ‖M.a₂‖ ≤ 1) (h3 : ‖M.a₃‖ ≤ 1)
    (h4 : ‖M.a₄‖ ≤ 1) (h6 : ‖M.a₆‖ ≤ 1)
    (hw : LongWEquation M W)
    (hflow : PowerSeries.derivative ((PowerSeries.X : PowerSeries K)*T) = PowerSeries.subst ((PowerSeries.X : PowerSeries K)*T) (longField M W))
    (H : AddSubgroup M.toAffine.Point) (param : parameterDisk p K ≃+ H)
    (he : ∀ q : parameterDisk p K, (param q).val = longGroupPoint M W T q.val)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    (n : ℕ) (x w : Col I (PairIndex I) → ZMod N)
    (scalar : (columnSplit I N w).1.1 = (columnSplit I N x).1.1),
    let Y : U := ⟨orbitMarkedPoint (n • Q) basis x,rankArchOrbitMem n Q basis x⟩
    let a := basis.symm (columnSplit I N w).1.2
    let θ := aff.trans (gridModelEquiv M₀ D d1 d2 d3 d4 d6).symm
    ∀ (i : I) (q r b₁ t : K), ‖q‖ ≤ ((p:ℝ)^6)⁻¹ → ‖r‖ ≤ ((p:ℝ)^6)⁻¹ →
      ‖b₁‖ ≤ ((p:ℝ)^6)⁻¹ → θ (π i a.val) ≠ 0 →
      P (π i Y.val) = P (π i a.val) + longGroupPoint M W T q →
      P (π i R) = longGroupPoint M W T r →
      σ (b i) = b₁ - longL M W T r →
      t = (n:K)*(((columnSplit I N w).1.1.val:K)/(N:K))*b₁ →
      σ (rankArchTorusSectionBeta E e s c k (h i Y)) =
        σ (B (θ (π i a.val))) + t - longL M W T q -
        longDiskSlope M (P (π i a.val)) (longGroupPoint M W T q) := by
  intro U
  obtain ⟨h,proj,base,div,zero⟩ := rankArchGeneratedFamily E e s c g₂ model k τ hc hs
    N (NeZero.pos N) π Q R hQ b free
  have hr₀ : R ∈ U := by
    rw [← hQ]
    exact U.nsmul_mem ((show AddSubgroup.zmultiples Q ≤ U from le_sup_left)
      (AddSubgroup.mem_zmultiples Q)) N
  let r₀ : U := ⟨R,hr₀⟩
  refine ⟨h,r₀,rfl,proj,fun i => base i r₀ rfl,fun i y => div i y r₀ rfl,zero,?_⟩
  intro D M₀ _ _ d1 d2 d3 d4 d6 coords B law K _ _ _ _ p _ _ cop σ M _ P hi hg₂ hx hy W T
    h1 h2 h3 h4 h6 hw hflow H param he basis n x w scalar Y a θ i q r b₁ t hq hr hb nz move hR val ht
  letI : Algebra F ℂ := τ.toRingHom.toAlgebra
  let A₀ : U := ⟨a.val,(show killedBy N G ≤ U from le_sup_right) a.property⟩
  have ha : N • A₀ = 0 := Subtype.ext a.property
  have hY : N • Y = (n*(columnSplit I N x).1.1.val) • r₀ :=
    chosenTowerHBDiv n Q basis x r₀ hQ.symm
  have label := rankArchGeneratedBeta E e s c k M₀ D d1 d2 d3 d4 d6 aff compat g₂ model τ deg hc hs
    he₀ a₀ b₀ image coords B law U π i (h i) (proj i) A₀ ha nz
  rw [scalar] at ht
  exact chosenTowerLocalHBMove E e s c g₂ g₃ model aff.toAddMonoidHom aff.injective compat τ k deg hc hs
    (NeZero.pos N) (π i) R Q hQ (free i) (h i) (proj i) (zero i)
    (rankMilneAffineOutside e he₀ a₀ b₀ image D aff compat) p cop σ M P hi hg₂ hx hy
    W T h1 h2 h3 h4 h6 hw hflow H param he A₀ Y r₀ n _ ha hY q r b₁ t hq hr hb _ _ _
    rfl move hR ((congrArg σ (base i r₀ rfl)).trans val) label rfl ht

#print axioms chosenTowerHBFamily
end Q484.HeightFull

