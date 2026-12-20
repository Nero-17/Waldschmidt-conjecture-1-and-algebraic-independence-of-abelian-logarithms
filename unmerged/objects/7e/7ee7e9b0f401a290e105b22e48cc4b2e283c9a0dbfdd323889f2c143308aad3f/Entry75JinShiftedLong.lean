import Q484.HeightFull.ChosenJinShiftAny
namespace Q484.HeightGrid
open Q484.Height Q484.HeightFull Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical PeriodPair
set_option maxHeartbeats 2200000

theorem entry75JinShiftedLong {K : Type} [Field K]
    (D₀ : WeierstrassCurve.Affine K) (M : WeierstrassCurve K)
    [M.IsElliptic] [D₀.IsElliptic]
    (a1 : D₀.a₁ = 0) (a2 : D₀.a₂ = 0) (a3 : D₀.a₃ = 0)
    (a4 : D₀.a₄ = -M.c₄/48) (a6 : D₀.a₆ = -M.c₆/864)
    (f : K →+* ℂ) (Λ : PeriodPair)
    (π : ℂ →+ (D₀.map f).toAffine.Point) (ker : ∀ z, π z = 0 ↔ z ∈ Λ.lattice)
    (coord : ∀ z ∉ Λ.lattice,
      ℘[Λ] z = affineCoords (D₀.map f).toAffine (π z) false ∧
      ℘'[Λ] z = 2*affineCoords (D₀.map f).toAffine (π z) true)
    (surj : Function.Surjective π) :
    ∃ t : ℂ →+ (M.map f).toAffine.Point, (∀ z, t z = 0 ↔ z ∈ Λ.lattice) ∧
      (∀ z ∉ Λ.lattice, ℘[Λ] z = affineCoords (M.map f).toAffine (t z) false + (M.map f).b₂/12 ∧
        ℘'[Λ] z = 2*affineCoords (M.map f).toAffine (t z) true +
          (M.map f).a₁*affineCoords (M.map f).toAffine (t z) false + (M.map f).a₃) ∧
      Function.Surjective t := by
  have s4 : f D₀.a₄ = -(M.map f).c₄/48 := by
    rw [a4,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₄]
  have s6 : f D₀.a₆ = -(M.map f).c₆/864 := by
    rw [a6,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₆]
  let e := gridModelEquiv (M.map f).toAffine (D₀.map f).toAffine
    ((congrArg f a1).trans (map_zero f)) ((congrArg f a2).trans (map_zero f))
    ((congrArg f a3).trans (map_zero f)) s4 s6
  refine ⟨e.symm.toAddMonoidHom.comp π,?_,?_,e.symm.surjective.comp surj⟩
  · intro z
    change e.symm (π z) = 0 ↔ _
    rw [← map_zero e.symm, e.symm.injective.eq_iff, ker]
  intro z hz
  change ℘[Λ] z = affineCoords (M.map f).toAffine (e.symm (π z)) false + _ ∧
    ℘'[Λ] z = 2*affineCoords (M.map f).toAffine (e.symm (π z)) true +
      (M.map f).a₁*affineCoords (M.map f).toAffine (e.symm (π z)) false + _
  rw [(coord z hz).1, (coord z hz).2]
  have hne := mt (ker z).mp hz
  cases h : π z with
  | zero => exact (hne h).elim
  | some x y hxy =>
    change x = x - (M.map f).b₂/12 + (M.map f).b₂/12 ∧
      2*y = 2*(y - ((M.map f).a₁*(x-(M.map f).b₂/12)+(M.map f).a₃)/2) +
        (M.map f).a₁*(x-(M.map f).b₂/12) + (M.map f).a₃
    constructor <;> ring

#print axioms entry75JinShiftedLong

variable {K L : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L] [DecidableEq K]

theorem entry75JinShiftedLongSize (D₀ : WeierstrassCurve.Affine K) (M : WeierstrassCurve K)
    [M.IsElliptic] [D₀.IsElliptic] {N : ℕ} [NeZero N]
    (a1 : D₀.a₁ = 0) (a2 : D₀.a₂ = 0) (a3 : D₀.a₃ = 0)
    (a4 : D₀.a₄ = -M.c₄/48) (a6 : D₀.a₆ = -M.c₆/864)
    {B : Type} [AddCommGroup B]
    (φ : B ≃+ D₀.Point) (lab : killedBy N B ≃+ ZMod N × ZMod N)
    (g : K →+* L) [(M.map g).IsElliptic] [Countable K] (f : K →+* ℂ)
    (Λ : PeriodPair)
    (π : ℂ →+ (D₀.map f).toAffine.Point) (ker : ∀ z, π z = 0 ↔ z ∈ Λ.lattice)
    (coord : ∀ z ∉ Λ.lattice,
      ℘[Λ] z = affineCoords (D₀.map f).toAffine (π z) false ∧
      ℘'[Λ] z = 2*affineCoords (D₀.map f).toAffine (π z) true)
    (surj : Function.Surjective π) :
    let s4 : g D₀.a₄ = -(M.map g).c₄/48 := by rw [a4,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₄]
    let s6 : g D₀.a₆ = -(M.map g).c₆/864 := by rw [a6,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₆]
    let inc := (rankArchDiskLong D₀ g (M.map g) a1 a2 a3 s4 s6).comp φ.toAddMonoidHom
    Function.Injective inc ∧ Nat.card {a : (M.map g).toAffine.Point // N • a = 0} = N^2 := by
  obtain ⟨t,ht,hc,hs⟩ := entry75JinShiftedLong D₀ M a1 a2 a3 a4 a6 f Λ π ker coord surj
  exact chosenJinShiftSizeAny D₀ M a1 a2 a3 a4 a6 φ lab g f Λ t ht hc hs

#print axioms entry75JinShiftedLongSize
end Q484.HeightGrid

