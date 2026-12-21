import Q484.CrystalFull.JetSectionEval
import Q484.Crystal.TraceTransportRamified

namespace Q484.CrystalFull
open PowerSeries IsLocalRing Q484.Crystal
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem jetModelEvaluation (B : Subring K) [IsLocalRing B]
    (mem : ∀ a : K, a ∈ B ↔ ‖a‖ ≤ 1)
    (v : K) (hv : ‖v‖ < 1) (g : PowerSeries B →+* K) (gx : g X = v)
    (gs : ∀ s : PowerSeries B, HasSum (fun n : ℕ => B.subtype (coeff n s)*v^n) (g s)) :
    let π := (residue (PowerSeries B)).comp (C : B →+* PowerSeries B)
    ∃ φ : PowerSeries B →+* B,
      (∀ s, (φ s : K) = g s) ∧ (∀ s, π (φ s) = residue (PowerSeries B) s) ∧
      (∀ a, π a ≠ 0 → IsUnit a) ∧ (∀ s, π (constantCoeff s) = residue (PowerSeries B) s) := by
  intro π
  let j := B.subtype
  have hj (a : B) : ‖j a‖ ≤ 1 := (mem _).mp a.property
  let φ : PowerSeries B →+* B := g.codRestrict B
    (fun s => (mem _).mpr (jetSection_eval_bound j hj v hv g gs s))
  have huπ (a : B) (ha : π a ≠ 0) : IsUnit a := by
    have h : IsUnit (C a) := (residue_ne_zero_iff_isUnit _).mp ha
    simpa using (isUnit_iff_constantCoeff.mp h)
  have zero : π (φ X) = 0 := by
    by_contra ne
    obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp (huπ _ ne)
    have h := congrArg j ha
    rw [map_mul,map_one] at h
    have hz : ‖j (φ X)*j a‖ < 1 := by
      rw [norm_mul,show j (φ X) = v from gx]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hj a)).trans_lt hv
    rw [h,norm_one] at hz
    exact (lt_irrefl _ hz)
  have hc (a : B) : φ (C a) = a := Subtype.ext (jetSection_eval_C j v g gs a)
  have hx : residue (PowerSeries B) X = 0 := by
    by_contra ne
    have h := isUnit_iff_constantCoeff.mp ((residue_ne_zero_iff_isUnit _).mp ne)
    simpa using h
  refine ⟨φ,fun _ => rfl,?_,huπ,?_⟩
  · intro s
    rw [eq_X_mul_shift_add_const s,map_add,map_mul,hc,map_add,map_mul,zero,zero_mul,zero_add,
    map_add,map_mul,hx,zero_mul,zero_add]
    rfl
  · intro s
    conv_rhs => rw [eq_X_mul_shift_add_const s,map_add,map_mul,hx,zero_mul,zero_add]
    rfl

end Q484.CrystalFull


