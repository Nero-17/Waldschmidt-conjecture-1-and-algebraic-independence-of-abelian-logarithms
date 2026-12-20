import Q484.HeightFull.ChosenTowerVectorAdd
import Q484.HeightFull.LongDiskVector
import Q484.HeightFull.RankArchGeneratedRowAxis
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
theorem chosenTowerLocalHB (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (c g₂ g₃ : L) (model : MarkedArchClassical E e s c g₂)
    (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
    (τ : F →ₐ[L] ℂ) (k : Fin E.degree) (deg : E.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    {G : Type} [AddCommGroup G] {N : ℕ} (pos : 0 < N)
    (π : G →+ A.pointsOver F)
    (R Q : G) (hQ : N • Q = R) (free : ∀ m : ℤ, m • π R = 0 → m = 0)
    (v : ↥(AddSubgroup.zmultiples Q ⊔ killedBy N G) →+ E.ambientPoints F)
    (proj : ∀ x, E.project _ (v x) = π x.val)
    (kill : ∀ x, N • x = 0 → π x.val = 0 → v x = 0)
    (out : (0 : A.pointsOver F).toMul.left (⊥ : PrimeSpectrum F) ∉ e ⁻¹ᵁ U L 2)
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
    (hflow : derivative (PowerSeries.X*T) = PowerSeries.subst (PowerSeries.X*T) (longField M W))
    (H : AddSubgroup M.toAffine.Point) (param : parameterDisk p K ≃+ H)
    (he : ∀ q : parameterDisk p K, (param q).val = longGroupPoint M W T q.val) :
    let U := AddSubgroup.zmultiples Q ⊔ killedBy N G
    let β := fun a : U => rankArchTorusSectionBeta E e s c k (v a)
    ∀ (a Y r₀ : U) (n t : ℕ), N • a = 0 → N • Y = (n*t) • r₀ →
    ∀ (q r : parameterDisk p K) (b : K), ‖b‖ ≤ ((p:ℝ)^6)⁻¹ →
    P (π (Y-a).val) = (param q).val → P (π r₀.val) = (param r).val →
    σ (β r₀) = b - longL M W T r.val →
    σ (β Y) = σ (β a) + (n:K)*((t:K)/(N:K))*b - longL M W T q.val -
      longDiskSlope M (P (π a.val)) (longGroupPoint M W T q.val) := by
  intro U β a Y r₀ n t ha hY q r b hb hq hr base
  let π₀ := π.comp U.subtype
  have add := chosenTowerVectorAdd E e s c g₂ g₃ model aff inj compat τ k deg hc hs v π₀ proj σ M P hg₂ hx hy
  have axis := rankArchGeneratedRowAxis E e s c g₂ model k τ deg hc hs π
    (AddEquiv.refl (A.pointsOver F)) R Q hQ free v proj kill out
  have ax (u w : U) (h : P (π₀ u) = 0 ∨ P (π₀ w) = 0 ∨ P (π₀ u) + P (π₀ w) = 0) :
      σ (β (u+w)) = σ (β u) + σ (β w) := by
    unfold β
    rw [← map_add]
    apply congrArg σ
    apply axis u w
    change E.project _ (v u) = 0 ∨ E.project _ (v w) = 0 ∨ E.project _ (v u) + E.project _ (v w) = 0
    rw [proj,proj]
    simp only [← map_add P,map_eq_zero_iff P hi] at h
    exact h
  obtain ⟨w,_,hw',eq⟩ := longDiskVector p M W T h1 h2 h3 h4 h6 hw hflow H param he
    (P.comp π₀) (σ ∘ β) add ax N cop a Y r₀ (n*t) ha hY q r hq hr
    (by change ‖σ (β r₀) + _‖ ≤ _; rw [base,sub_add_cancel]; exact hb)
  change (N:K)*w = ((n*t:ℕ):K)*(σ (β r₀) + _) at hw'
  rw [base,sub_add_cancel,Nat.cast_mul] at hw'
  have hn : (N:K) ≠ 0 := by exact_mod_cast pos.ne'
  have ew : w = (n:K)*((t:K)/(N:K))*b := by
    apply mul_left_cancel₀ hn
    rw [hw']
    field_simp
  rw [ew,he] at eq
  exact eq
#print axioms chosenTowerLocalHB
end Q484.HeightFull



