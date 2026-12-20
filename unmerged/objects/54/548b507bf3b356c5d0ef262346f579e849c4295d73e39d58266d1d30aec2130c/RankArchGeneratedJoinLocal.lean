import Q484.HeightFull.RankArchGeneratedFrame
import Q484.HeightFull.MarkedOrbitZeta
import Q484.HeightFull.MarkedOrbitLocalAligned
namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid Q484.HeightDisk Q484.Signed
open scoped Classical
set_option maxHeartbeats 1600000

theorem rankArchGeneratedJoinLocal {I : Type} (B : WeierstrassCurve.Affine ℤ)
    (prime : ℕ) [hp : Fact prime.Prime] :
    let B₀ := WeierstrassCurve.map B (Int.castRingHom ℚ)
    let Bp := WeierstrassCurve.map B (Int.castRingHom ℚ_[prime])
    ∀ [Bp.IsElliptic] (Wp Tp : PowerSeries ℚ_[prime])
      (P : I → B₀.toAffine.Point) (n₀ : ℕ)
      (q : B₀.toAffine.Point →+ ℚ_[prime]) (log : Bp.toAffine.Point →+ ℚ_[prime])
      (_ : log.comp (bernardiActualPoint B prime) = q)
      (_ : ∀ X₀ : Bp.toAffine.Point, ‖log (n₀ • X₀)‖ ≤ ((prime:ℝ)^10)⁻¹ ∧
        n₀ • X₀ = longGroupPoint Bp Wp Tp (log (n₀ • X₀)))
      (_ : ∀ i, (markedOrbitS B₀ (n₀ • P i) : ℚ_[prime]) =
        -2 * longShortX Bp Wp Tp (q (n₀ • P i)) / longShortY Bp Wp Tp (q (n₀ • P i)))
      (R₀ : PowerSeries ℚ_[prime]),
    let pts := fun i => n₀ • P i
    let tm := fun a => cmZeta ((bernardiCurve B).map (algebraMap ℚ ℚ_[prime])) R₀ (q a) -
      1 / (markedOrbitS B₀ a : ℚ_[prime])
    (∀ i, cmZeta ((bernardiCurve B).map (algebraMap ℚ ℚ_[prime])) R₀ (q (pts i)) =
      longL Bp Wp Tp (q (pts i))) →
    (∀ i, ‖q (pts i)‖ ≤ ((prime:ℝ)^6)⁻¹) ∧
    ∀ i, tm (pts i) = longL Bp Wp Tp (q (pts i)) -
      1 / (-2 * longShortX Bp Wp Tp (q (pts i)) / longShortY Bp Wp Tp (q (pts i))) := by
  intro B₀ Bp _ Wp Tp P n₀ q log same deep hsP R₀ pts tm hχ
  constructor
  · intro i
    have hh := (deep (bernardiActualPoint B prime (P i))).1
    have eq : q (pts i) = log (n₀ • bernardiActualPoint B prime (P i)) := by
      rw [← same,AddMonoidHom.comp_apply]
      unfold pts
      rw [map_nsmul]
    rw [eq]
    have hp0 : 0 < (prime:ℝ) := by exact_mod_cast hp.out.pos
    exact hh.trans (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (show 1 ≤ (prime:ℝ) by exact_mod_cast hp.out.one_le) (by decide)))
  · intro i
    unfold tm
    rw [hχ i]
    unfold pts
    rw [hsP i]

#print axioms rankArchGeneratedJoinLocal
end Q484.HeightFull
