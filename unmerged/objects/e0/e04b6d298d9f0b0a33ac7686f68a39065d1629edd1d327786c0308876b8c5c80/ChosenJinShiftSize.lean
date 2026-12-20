import Q484.HeightFull.ChosenJinLabel
import Q484.HeightFull.ReceiveLabelCard
namespace Q484.HeightGrid
open Q484.Height Q484.HeightFull Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
variable {K L : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2600000
variable [DecidableEq K]
open scoped PeriodPair
theorem chosenJinShiftSize (D₀ : WeierstrassCurve.Affine K) (M : WeierstrassCurve K)
    [M.IsElliptic] [D₀.IsElliptic] {N : ℕ} [NeZero N]
    (a1 : D₀.a₁ = 0) (a2 : D₀.a₂ = 0) (a3 : D₀.a₃ = 0)
    (a4 : D₀.a₄ = -M.c₄/48) (a6 : D₀.a₆ = -M.c₆/864)
    {B : Type} [AddCommGroup B]
    (φ : B ≃+ D₀.Point) (lab : killedBy N B ≃+ ZMod N × ZMod N)
    (g : K →+* L) [(M.map g).IsElliptic] [Countable K] (f : K →+* ℂ)
    (size : Cardinal.mk L ≤ Cardinal.mk ℂ) (Λ : PeriodPair)
    (π : ℂ →+ (M.map f).toAffine.Point) (ker : ∀ z, π z = 0 ↔ z ∈ Λ.lattice)
    (coord : ∀ z ∉ Λ.lattice,
      ℘[Λ] z = affineCoords (M.map f).toAffine (π z) false + (M.map f).b₂/12 ∧
      ℘'[Λ] z = 2*affineCoords (M.map f).toAffine (π z) true +
        (M.map f).a₁*affineCoords (M.map f).toAffine (π z) false + (M.map f).a₃)
    (surj : Function.Surjective π) :
    let s4 : g D₀.a₄ = -(M.map g).c₄/48 := by rw [a4,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₄]
    let s6 : g D₀.a₆ = -(M.map g).c₆/864 := by rw [a6,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₆]
    let inc := (rankArchDiskLong D₀ g (M.map g) a1 a2 a3 s4 s6).comp φ.toAddMonoidHom
    Function.Injective inc ∧ Nat.card {a : (M.map g).toAffine.Point // N • a = 0} = N^2 := by
  intro s4 s6 inc
  have card : Nat.card (killedBy N D₀.Point) = N^2 := by
    rw [Nat.card_congr ((centerRestrict N φ).symm.trans lab).toEquiv,
      Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card,pow_two]
  exact ⟨(rankArchDiskLong_spec D₀ g (M.map g) a1 a2 a3 s4 s6).1.comp φ.injective,
    jetPointMap_card_size D₀ M (centerRestrict N (gridModelEquiv M.toAffine D₀ a1 a2 a3 a4 a6))
      g card (Nat.pos_of_ne_zero (NeZero.ne N)) f size Λ π ker coord surj⟩
#print axioms chosenJinShiftSize
end Q484.HeightGrid
