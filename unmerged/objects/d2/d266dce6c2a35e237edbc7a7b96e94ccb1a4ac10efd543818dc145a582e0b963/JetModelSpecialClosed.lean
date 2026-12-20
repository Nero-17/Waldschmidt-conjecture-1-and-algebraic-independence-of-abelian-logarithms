import Q484.CrystalFull.JetModelHensel
import Q484.Crystal.TraceResidueClosed

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing Polynomial
theorem jetModelSpecialClosed {K : Type} [NormedField K] [IsAlgClosed K]
    (R : Subring K) [IsLocalRing R] (mem : ∀ a : K, a ∈ R ↔ ‖a‖ ≤ 1) :
    IsAlgClosed (ResidueField (PowerSeries R)) := by
  let B : ValuationSubring K :=
    { R with
      mem_or_inv_mem' := by
        intro x
        change x ∈ R ∨ x⁻¹ ∈ R
        rw [mem,mem,norm_inv]
        exact (le_total ‖x‖ 1).imp_right (fun h => inv_le_one_of_one_le₀ h) }
  let π := (residue (PowerSeries R)).comp (PowerSeries.C : R →+* PowerSeries R)
  have surj : Function.Surjective π := by
    intro a
    obtain ⟨s,rfl⟩ := residue_surjective a
    refine ⟨PowerSeries.constantCoeff s,?_⟩
    change residue (PowerSeries R) _ = _
    rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,jetModelHensel_mem]
    simp
  apply IsAlgClosed.of_exists_root
  intro p hm hp
  have lift : p ∈ Polynomial.lifts π := by
    rw [lifts_iff_coeff_lifts]
    exact fun n => surj _
  obtain ⟨q,hq,hd,hmon⟩ := lifts_and_degree_eq_and_monic lift hm
  let j : B →+* K := algebraMap B K
  have hdeg : (q.map j).degree ≠ 0 := by
    rw [degree_map_eq_of_injective (IsFractionRing.injective B K),hd]
    exact (degree_pos_of_irreducible hp).ne'
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _ hdeg
  rw [IsRoot] at hx
  have hi : IsIntegral B x := by
    refine ⟨q,hmon,?_⟩
    rw [← eval_map]
    exact hx
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have he : q.eval y = 0 := by
    apply IsFractionRing.injective B K
    rw [map_zero, ← eval_map_apply,hy]
    exact hx
  exact ⟨π y, by rw [← hq, eval_map_apply,he,map_zero]⟩
end Q484.CrystalFull
