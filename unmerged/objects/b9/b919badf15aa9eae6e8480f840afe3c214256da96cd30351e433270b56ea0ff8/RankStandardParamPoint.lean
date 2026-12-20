import Q484.HeightFull.RankStandardParamEquation

namespace Q484.Height
open Filter Topology WeierstrassCurve.Affine
open scoped Classical
local instance paramPointPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem rankParamReconstruct (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) (t w : ℚ_[p.val])
    (h : w = rankParamCubic (W.map (Int.castRingHom ℚ_[p.val])) t w) :
    ∃ A : bernardiFibre W p,
      -(bernardiActualX W p.val A / bernardiActualY W p.val A) = t ∧
      -(bernardiActualY W p.val A)⁻¹ = w ∧
      (A ≠ 0 → bernardiActualY W p.val A ≠ 0) := by
  by_cases hw : w = 0
  · subst w
    have ht : t = 0 := by simpa [rankParamCubic,eq_comm] using h
    exact ⟨0, by simp [ht,bernardiActualX], by simp [bernardiActualY], fun ne => (ne rfl).elim⟩
  haveI : (W.map (Int.castRingHom ℚ_[p.val])).IsElliptic := by
    constructor
    simp only [WeierstrassCurve.Affine.map, WeierstrassCurve.map_Δ, Int.coe_castRingHom,
      isUnit_iff_ne_zero]
    exact_mod_cast hW
  have he : (W.map (Int.castRingHom ℚ_[p.val])).Nonsingular (t/w) (-1/w) := by
    rw [← equation_iff_nonsingular,equation_iff]
    unfold rankParamCubic at h
    field_simp
    linear_combination h
  refine ⟨Point.some _ _ he, ?_, ?_, ?_⟩
  · change -(t/w / (-1/w)) = t
    field_simp
  · change -(-1/w)⁻¹ = w
    simp [div_neg]
  · exact fun _ => div_ne_zero (by norm_num) hw

theorem rankParamInj (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (A B : bernardiFibre W p)
    (ha : A ≠ 0 → bernardiActualY W p.val A ≠ 0)
    (hb : B ≠ 0 → bernardiActualY W p.val B ≠ 0)
    (ht : -(bernardiActualX W p.val A / bernardiActualY W p.val A) =
      -(bernardiActualX W p.val B / bernardiActualY W p.val B))
    (hw : -(bernardiActualY W p.val A)⁻¹ = -(bernardiActualY W p.val B)⁻¹) : A = B := by
  have h := inv_injective (neg_injective hw)
  cases A with
  | zero =>
    by_contra ne
    exact hb (Ne.symm ne) h.symm
  | some x y hx =>
    have ny : y ≠ 0 := ha (by simp)
    cases B with
    | zero => exact (ny h).elim
    | some a b hab =>
      change y = b at h
      subst b
      change -(x/y) = -(a/y) at ht
      have e := (div_left_inj' ny).mp (neg_injective ht)
      subst a
      rfl
end Q484.Height
#print axioms Q484.Height.rankParamReconstruct
#print axioms Q484.Height.rankParamInj
