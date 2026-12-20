import Q484.HeightFull.ChosenTowerLocalHB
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
theorem chosenTowerLocalHBMove (E : VectorExtension A)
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
    ∀ (q r b w : K), ‖q‖ ≤ ((p:ℝ)^6)⁻¹ → ‖r‖ ≤ ((p:ℝ)^6)⁻¹ → ‖b‖ ≤ ((p:ℝ)^6)⁻¹ →
    ∀ (V : M.toAffine.Point) (coord value : F),
    P (π a.val) = V →
    P (π Y.val) = V + longGroupPoint M W T q →
    P (π r₀.val) = longGroupPoint M W T r →
    σ (β r₀) = b - longL M W T r →
    β a = coord → β Y = value → w = (n:K)*((t:K)/(N:K))*b →
    σ value = σ coord + w - longL M W T q - longDiskSlope M V (longGroupPoint M W T q) := by
  intro U β a Y r₀ n t ha hY q r b w hq hr hb V coord value hv move hR base hc₀ hy₀ hw₀
  have hq' : P (π (Y-a).val) = (param ⟨q,hq⟩).val := by
    change P (π (Y.val-a.val)) = _
    rw [map_sub,map_sub,move,hv,he,add_sub_cancel_left]
  have hr' : P (π r₀.val) = (param ⟨r,hr⟩).val := hR.trans (he ⟨r,hr⟩).symm
  rw [← hc₀,← hy₀,hw₀,← hv]
  exact chosenTowerLocalHB E e s c g₂ g₃ model aff inj compat τ k deg hc hs pos π R Q hQ free
    v proj kill out p cop σ M P hi hg₂ hx hy W T h1 h2 h3 h4 h6 hw hflow H param he
    a Y r₀ n t ha hY ⟨q,hq⟩ ⟨r,hr⟩ b hb hq' hr' base
#print axioms chosenTowerLocalHBMove
end Q484.HeightFull
