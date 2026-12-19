import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.RingTheory.Valuation.ValuationSubring

namespace Q484.CrystalFull
open WeierstrassCurve

variable {K : Type*} [Field K] (B : ValuationSubring K)

private theorem deuring72_root_mem (a : Kˣ) (h : (a : K) ^ 12 ∈ B) :
    (a : K) ∈ B := by
  rcases B.mem_or_inv_mem (a : K) with ha | ha
  · exact ha
  have hh := B.toSubring.mul_mem h (B.toSubring.pow_mem ha 11)
  have e : (a : K) ^ 12 * (a : K)⁻¹ ^ 11 = (a : K) := by
    rw [show (12 : ℕ) = 1 + 11 from rfl, pow_add, pow_one, mul_assoc,
      ← mul_pow, mul_inv_cancel₀ a.ne_zero, one_pow, mul_one]
  rwa [e] at hh

private theorem deuring72_change_inv_mem
    (W V : WeierstrassCurve B) [W.IsElliptic] [V.IsElliptic]
    (v : WeierstrassCurve.VariableChange K)
    (h : v • W.map B.toSubring.subtype = V.map B.toSubring.subtype) :
    ((v.u⁻¹ : Kˣ) : K) ∈ B := by
  apply deuring72_root_mem
  have hd := congrArg WeierstrassCurve.Δ h
  rw [variableChange_Δ, map_Δ, map_Δ] at hd
  obtain ⟨w, hw⟩ := W.isUnit_Δ
  rw [← hw] at hd
  have e : ((v.u⁻¹ : Kˣ) : K) ^ 12 =
      B.toSubring.subtype (V.Δ * (↑(w⁻¹) : B)) := by
    rw [map_mul, ← hd, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  rw [e]
  exact (V.Δ * (↑(w⁻¹) : B) : B).property

theorem deuring72_change_unit
    (W V : WeierstrassCurve B) [W.IsElliptic] [V.IsElliptic]
    (v : WeierstrassCurve.VariableChange K)
    (h : v • W.map B.toSubring.subtype = V.map B.toSubring.subtype) :
    ∃ u : Bˣ, Units.map B.toSubring.subtype u = v.u := by
  have hi := deuring72_change_inv_mem B W V v h
  have rev : v⁻¹ • V.map B.toSubring.subtype = W.map B.toSubring.subtype := by
    rw [← h, inv_smul_smul]
  have hu := deuring72_change_inv_mem B V W v⁻¹ rev
  change ((v.u⁻¹⁻¹ : Kˣ) : K) ∈ B at hu
  rw [inv_inv] at hu
  let u : Bˣ := ⟨⟨v.u, hu⟩, ⟨↑(v.u⁻¹), hi⟩,
    Subtype.ext v.u.mul_inv, Subtype.ext v.u.inv_mul⟩
  exact ⟨u, Units.ext rfl⟩

#print axioms deuring72_change_unit

end Q484.CrystalFull
