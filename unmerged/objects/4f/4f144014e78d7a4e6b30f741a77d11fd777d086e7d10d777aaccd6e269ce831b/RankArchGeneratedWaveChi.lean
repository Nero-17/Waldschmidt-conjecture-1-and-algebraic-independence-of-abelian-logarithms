import Q484.HeightComplex.RankArchTorLog
namespace Q484.Height
open Q484.HeightFull Q484.HeightDisk Q484.HeightGrid PowerSeries Q484.Signed
open scoped Classical
local instance waveChiPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 1600000
variable (B : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
local notation "E" => WeierstrassCurve.map B (Int.castRingHom ℚ_[p.val])
local notation "M" => WeierstrassCurve.map B (Int.castRingHom ℚ)

theorem rankArchGeneratedWaveChi {I : Type} [(E).IsElliptic]
    {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve B) R)
    (W T : PowerSeries ℚ_[p.val]) (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (P : I → (M).toAffine.Point) (m : ℕ)
    (q : (M).toAffine.Point →+ ℚ_[p.val]) (log : (E).toAffine.Point →+ ℚ_[p.val])
    (same : log.comp (bernardiActualPoint B p.val) = q)
    (deep : ∀ X₀ : (E).toAffine.Point, ‖log (m • X₀)‖ ≤ ((p.val:ℝ)^10)⁻¹ ∧
      m • X₀ = longGroupPoint E W T (log (m • X₀))) :
    let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
    let short := R₀ + C ((B.b₂ : ℚ_[p.val])/12)
    (∀ a ∈ AddSubgroup.closure (Set.range P), m • a ≠ 0 →
      q (m • a) ≠ 0 ∧ bernardiSum short (q (m • a)) ≠ 0 ∧
      cmZeta ((bernardiCurve B).map (algebraMap ℚ ℚ_[p.val])) R₀ (q (m • a)) =
        (∑' n : ℕ, coeff n (derivative (bernardiSeries short)) * (q (m • a))^n) /
          bernardiSum short (q (m • a))) →
    (∀ i, m • P i ≠ 0) →
    (∀ i, cmZeta ((bernardiCurve B).map (algebraMap ℚ ℚ_[p.val])) R₀ (q (m • P i)) =
      longL E W T (q (m • P i))) ∧ (∀ i, q (m • P i) ≠ 0) := by
  intro R₀ short chi nz
  have triple (i : I) := chi (P i) (AddSubgroup.subset_closure ⟨i,rfl⟩) (nz i)
  refine ⟨?_,fun i => (triple i).1⟩
  intro i
  refine rankArchTorZeta B p d W T hw hflow _ ?_ (triple i)
  rw [← same, AddMonoidHom.comp_apply, map_nsmul]
  have hp0 : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  exact (deep (bernardiActualPoint B p.val (P i))).1.trans (inv_anti₀ (by positivity)
    (pow_le_pow_right₀ (show 1 ≤ (p.val:ℝ) by exact_mod_cast p.property.one_le) (by decide)))

#print axioms rankArchGeneratedWaveChi
end Q484.Height
