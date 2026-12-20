import Q484.CrystalFull.LiftLeading
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing

theorem linear_marking_over.weierstrass {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {B : ValuationSubring K} [DecidableEq (ResidueField B)] {F : IntermediateField ℚ K}
    {V W : WeierstrassCurve.Affine (ResidueField B)} [V.IsElliptic] [W.IsElliptic]
    {e : V.Point ≃+ W.Point} (h : linear_marking_over B F e) :
    ∃ (u : (integralPart B.toSubring F)ˣ) (r s t : integralPart B.toSubring F),
      let ρ := (residue B).comp (integralPart B.toSubring F).subtype
      ∀ x : V.Point, x ≠ 0 →
        affineCoords W (e x) false = ρ ↑u ^ 2 * affineCoords V x false + ρ r ∧
        affineCoords W (e x) true = ρ ↑u ^ 3 * affineCoords V x true +
          ρ ↑u ^ 2 * ρ s * affineCoords V x false + ρ t := by
  haveI := trace_residue_closed B
  obtain ⟨a,b,c,d,t,⟨v,rfl⟩,⟨w,rfl⟩,eq⟩ := h.units
  let ρ := (residue B).comp (integralPart B.toSubring F).subtype
  have rel : ρ ↑w ^ 2 = ρ ↑v ^ 3 := marking_leading_relation e _ _ _ _ _ eq
  have inv : ρ ↑(v⁻¹) * ρ ↑v = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  have sq : ρ ↑(w * v⁻¹) ^ 2 = ρ ↑v := by
    rw [Units.val_mul,map_mul,mul_pow,rel]
    linear_combination (ρ ↑v * (ρ ↑(v⁻¹) * ρ ↑v + 1)) * inv
  have cube : ρ ↑(w * v⁻¹) ^ 3 = ρ ↑w := by
    rw [pow_succ,sq,Units.val_mul,map_mul]
    linear_combination ρ ↑w * inv
  refine ⟨w * v⁻¹,b,↑(v⁻¹) * d,t,?_⟩
  change ∀ x : V.Point, x ≠ 0 →
    affineCoords W (e x) false = ρ ↑(w * v⁻¹) ^ 2 * affineCoords V x false + ρ b ∧
    affineCoords W (e x) true = ρ ↑(w * v⁻¹) ^ 3 * affineCoords V x true +
      ρ ↑(w * v⁻¹) ^ 2 * ρ (↑(v⁻¹) * d) * affineCoords V x false + ρ t
  intro x hx
  rw [sq,cube,map_mul,← mul_assoc, mul_comm (ρ ↑v) (ρ ↑(v⁻¹)),inv,one_mul]
  exact eq x hx

end Q484.CrystalFull
