import Q484.HeightFull.RankMilneRealUniformization

namespace Q484.HeightFull
open Q484.Height WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 1500000

theorem rankMilneConjWp (L : PeriodPair)
    (stable : ∀ z, z ∈ L.lattice → star z ∈ L.lattice) (z : ℂ) :
    L.weierstrassP (star z) = star (L.weierstrassP z) ∧
    L.derivWeierstrassP (star z) = star (L.derivWeierstrassP z) := by
  let e : L.lattice ≃ L.lattice :=
    { toFun := fun a => ⟨star a.val, stable _ a.property⟩
      invFun := fun a => ⟨star a.val, stable _ a.property⟩
      left_inv := fun a => Subtype.ext (star_star _)
      right_inv := fun a => Subtype.ext (star_star _) }
  have he (a : L.lattice) : (e a).val = star a.val := rfl
  constructor
  · rw [← L.weierstrassPExcept_add 0,← L.weierstrassPExcept_add 0 z]
    unfold PeriodPair.weierstrassPExcept
    rw [star_add,tsum_star]
    congr 1
    · rw [← e.tsum_eq]
      apply tsum_congr
      intro a
      by_cases ha : a = 0
      · simp [he, ha]
      · simp [he,star_div₀,ha]
    · simp [star_div₀]
  · unfold PeriodPair.derivWeierstrassP
    rw [star_neg,tsum_star,← e.tsum_eq,neg_inj]
    apply tsum_congr
    intro a
    simp [he,star_div₀]

theorem rankMilneConjPi {K : Type} [Field K] [CharZero K]
    (τ : K →+* ℂ) (σ : K ≃+* K) (hτ : ∀ x, τ (σ x) = star (τ x))
    (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (hE : (E.map σ.toRingHom).toAffine = E)
    (c : AddMonoid.End E.Point) (hc : Function.Injective c)
    (hx : ∀ y, markedX (c y) = σ (markedX y))
    (hy : ∀ y, markedY (c y) = σ (markedY y))
    (L : PeriodPair) (π : ℂ →+ (E.map τ).toAffine.Point)
    (ker : ∀ z, π z = 0 ↔ z ∈ L.lattice)
    (coords : ∀ z, z ∉ L.lattice → ∃ x y h, π z = .some x y h ∧
      x + (E.map τ).b₂/12 = L.weierstrassP z ∧
      2*y + (E.map τ).a₁*x + (E.map τ).a₃ = L.derivWeierstrassP z)
    (stable : ∀ z, z ∈ L.lattice → star z ∈ L.lattice) :
    ∀ z x, π z = abscissaPoint E τ x → π (star z) = abscissaPoint E τ (c x) := by
  intro z x eq
  have inj := abscissaPoint_injective E τ
  by_cases hz : z ∈ L.lattice
  · have h0 := (map_eq_zero_iff _ inj).mp (eq.symm.trans ((ker z).mpr hz))
    rw [h0,map_zero,map_zero]
    exact (ker _).mpr (stable _ hz)
  have hs : star z ∉ L.lattice := fun h => hz (by simpa using stable _ h)
  have ha : star (E.map τ).a₁ = (E.map τ).a₁ := by
    change star (τ E.a₁) = τ E.a₁
    rw [← hτ]
    exact congrArg τ (congrArg (fun A : WeierstrassCurve.Affine K => A.a₁) hE)
  have hd : star (E.map τ).a₃ = (E.map τ).a₃ := by
    change star (τ E.a₃) = τ E.a₃
    rw [← hτ]
    exact congrArg τ (congrArg (fun A : WeierstrassCurve.Affine K => A.a₃) hE)
  have hb : star (E.map τ).b₂ = (E.map τ).b₂ := by
    rw [WeierstrassCurve.map_b₂,← hτ]
    have h := congrArg (fun A : WeierstrassCurve.Affine K => A.b₂) hE
    change (E.map σ.toRingHom).b₂ = E.b₂ at h
    rw [WeierstrassCurve.map_b₂] at h
    exact congrArg τ h
  have ax (a : E.Point) : markedX (abscissaPoint E τ a) = τ (markedX a) := by
    cases a with
    | zero => exact (map_zero τ).symm
    | some _ => rfl
  have ay (a : E.Point) : markedY (abscissaPoint E τ a) = τ (markedY a) := by
    cases a with
    | zero => exact (map_zero τ).symm
    | some u v _ => change 2*τ v = τ (2*v); rw [map_mul,map_ofNat]
  obtain ⟨u,v,h,e,ex,ey⟩ := coords z hz
  obtain ⟨a,b,k,f,fx,fy⟩ := coords _ hs
  obtain ⟨wp,dp⟩ := rankMilneConjWp L stable z
  rw [← fx,← ex,star_add,star_div₀,hb,star_ofNat] at wp
  have ua := add_right_cancel wp
  rw [← fy,← ey,star_add,star_add,star_mul (E.map τ).a₁,ha,hd,← ua,mul_comm a (E.map τ).a₁] at dp
  apply markedPoint_unique two_ne_zero
  · rw [ker,map_eq_zero_iff _ inj,map_eq_zero_iff _ hc,← map_eq_zero_iff _ inj,← eq,ker]
    exact iff_of_false hs hz
  · rw [ax,hx,hτ,← ax,← eq,e,f]
    exact ua
  · rw [ay,hy,hτ,← ay,← eq,e,f]
    exact add_right_cancel (add_right_cancel dp)

#print axioms rankMilneConjPi
end Q484.HeightFull



