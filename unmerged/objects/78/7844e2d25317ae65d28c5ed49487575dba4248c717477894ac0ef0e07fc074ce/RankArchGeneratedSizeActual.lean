import Q484.HeightFull.RankArchGeneratedSize
import Q484.HeightFull.MarkedArchClassical
namespace Q484.HeightFull
open Q484.Height Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
set_option maxHeartbeats 3000000
theorem rankArchGeneratedSizeActual {K F L A : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field F] [NumberField F] [Algebra K F] [Field L] [DecidableEq L] [AddCommGroup A]
    (τ : F →ₐ[K] ℂ) (σ : F →+* L) (B : WeierstrassCurve.Affine ℤ) {N : ℕ} (pos : 0 < N)
    (π : ℂ →+ A) (Λ : ℤ × ℤ →+ ℂ) (periods : FW.Periods)
    (eq : ∀ k, Λ k = FW.period periods k) (onto : Function.Surjective π)
    (ker : ∀ w, π w = 0 ↔ ∃ a, Λ a = w) :
    let g₂ := algebraMap ℚ K ((B.c₄ : ℚ)/12)
    let g₃ := algebraMap ℚ K ((B.c₆ : ℚ)/216)
    let M₀ := WeierstrassCurve.map B (Int.castRingHom F)
    let D := ((markedShort g₂ g₃).baseChange K).baseChange ℂ
    ∀ [M₀.IsElliptic] [D.IsElliptic] (_ : A ≃+ D.Point),
    Nat.card (killedBy N M₀.toAffine.Point) = N^2 →
    Nat.card {a : (M₀.map σ).toAffine.Point // N • a = 0} = N^2 := by
  intro g₂ g₃ M₀ D _ _ u card
  letI : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  apply rankArchGeneratedSize M₀ σ τ.toRingHom pos card
  have inj : Function.Injective Λ := by
    intro v w h
    have hz : Λ (v-w) = 0 := by rw [map_sub,h,sub_self]
    rw [eq] at hz
    have he := periods.independent ((v-w).1 : ℝ) ((v-w).2 : ℝ) (by
      simpa [FW.period] using hz)
    exact sub_eq_zero.mp (Prod.ext (by exact_mod_cast he.1) (by exact_mod_cast he.2))
  let T := M₀.map τ.toRingHom
  haveI : T.IsElliptic := by
    constructor
    rw [show T = M₀.map τ.toRingHom from rfl,WeierstrassCurve.map_Δ]
    exact M₀.isUnit_Δ.map _
  obtain ⟨_,_,h4,h6,_⟩ := rankArchPlaneCast K B τ.toRingHom
  have castEq (z : K) : algebraMap K ℂ (algebraMap K K z) = τ.toRingHom (algebraMap K F z) := by
    simp
  have r4 : D.a₄ = -T.c₄/48 := (castEq (-g₂/4)).trans h4
  have r6 : D.a₆ = -T.c₆/864 := (castEq (-g₃/4)).trans h6
  have z : algebraMap K ℂ (algebraMap K K 0) = 0 := by simp
  let θ := u.trans (gridModelEquiv T.toAffine D z z z r4 r6).symm
  exact complexTorsion_card_of_basis N ((centerRestrict N θ).symm.trans
    (periodBasis π Λ onto inj ker N pos.ne')) pos.ne'
#print axioms rankArchGeneratedSizeActual
end Q484.HeightFull
