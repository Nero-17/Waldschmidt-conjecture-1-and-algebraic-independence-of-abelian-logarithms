import Q484.SignedFull.DirectPsiTowerMoveXY
import Q484.HeightComplex.RankArchDiskLongJet
import Q484.HeightFull.RankArchTorusRow
namespace Q484.Signed.Direct
open Q484.Height Q484.Crystal Q484.HeightDisk Q484.Height.SigmaPeriods WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2200000
variable {D K L : Type} [Field D] [Field K] [NumberField K] [DecidableEq K] [Algebra D K]
    [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]
    (C₀ : WeierstrassCurve.Affine D) [(C₀.baseChange K).IsElliptic]
    (M : WeierstrassCurve K) [M.IsElliptic] (g : K →+* L)
    (h1 : (C₀.baseChange K).a₁ = 0) (h2 : (C₀.baseChange K).a₂ = 0)
    (h3 : (C₀.baseChange K).a₃ = 0) (h4 : (C₀.baseChange K).a₄ = -M.c₄/48)
    (h6 : (C₀.baseChange K).a₆ = -M.c₆/864)
variable {I G A₀ A₁ : Type} [LinearOrder I] [AddCommGroup G] [AddCommGroup A₀] [AddCommGroup A₁]
    {N : ℕ} [NeZero N] (base : G → I → A₁) (φ : A₁ → Point (C₀.baseChange K))
    (vec : ZMod N → G → (Fin 2 → A₀) → (Fin 2 → A₁) → (I ⊕ (Bool × Fin 2)) → K)
    (r : ZMod N) (z : G) (a : Fin 2 → A₀) (b : Fin 2 → A₁)
open Q484.HeightGrid Q484.Height.MarkedProjection
include h1 h2 h3 h4 h6 in
theorem chosenTowerLocalXY [(M.map g).IsElliptic]
    (s4 : g (C₀.baseChange K).a₄ = -(M.map g).c₄/48)
    (s6 : g (C₀.baseChange K).a₆ = -(M.map g).c₆/864)
    (aff : A₁ ≃+ (C₀.baseChange K).Point)
    (π : I → G →+ A₁) (HB : AddSubgroup A₁)
    (hb : ∀ i, base z i = π i z)
    (nz : ∀ j : PairIndex I, rankArchTorusRow (π j.val.1) HB z ≠ 0) :
    let P := (rankArchDiskLong (C₀.baseChange K) g (M.map g) h1 h2 h3 s4 s6).comp aff.toAddMonoidHom
    let u := rawWindowMoving C₀ base aff vec r z a b
    (∀ i, g (u i 0) = affineCoords (M.map g).toAffine (P (π i z)) false + (M.map g).b₂/12) ∧
    (∀ i, g (u i 1) = 2*affineCoords (M.map g).toAffine (P (π i z)) true +
      (M.map g).a₁*affineCoords (M.map g).toAffine (P (π i z)) false + (M.map g).a₃) := by
  intro P u
  have hn (i : I) : aff (base z i) ≠ 0 := by
    intro he
    rw [hb i] at he
    have hz : π i z = 0 := aff.injective (he.trans (map_zero aff).symm)
    exact nz ⟨(i,i),le_rfl⟩ ((rankArchTorusRow_zero (π i) HB z).mpr (hz ▸ HB.zero_mem))
  refine psiTowerMoveXYOrbit C₀ M g h1 h2 h3 h4 h6 base aff vec r z a b hn P π z ?_
  intro i
  rw [hb i]
  exact rankArchDiskLongJet M (C₀.baseChange K) g h1 h2 h3 h4 h6 s4 s6 (aff (π i z))
#print axioms chosenTowerLocalXY
end Q484.Signed.Direct
