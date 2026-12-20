import Q484.CrystalFull.JetModelBall
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull
variable {F K : Type} [Field F] [NormedField K] [IsUltrametricDist K] (ι : F →+* K)
def transportIntegralPlace : ValuationSubring F where
  toSubring := (traceTransportBall K).comap ι
  mem_or_inv_mem' x := by
    change ‖ι x‖ ≤ 1 ∨ ‖ι (x⁻¹)‖ ≤ 1
    rw [map_inv₀,norm_inv]
    exact or_iff_not_imp_left.mpr fun h => inv_le_one_of_one_le₀ (le_of_not_ge h)

def transportIntegralEmbedding : transportIntegralPlace ι →+* traceTransportBall K :=
  (ι.comp (transportIntegralPlace ι).toSubring.subtype).codRestrict (traceTransportBall K)
    (fun x => x.property)

theorem transportIntegralEmbedding_comp :
    (traceTransportBall K).subtype.comp (transportIntegralEmbedding ι) =
      ι.comp (algebraMap (transportIntegralPlace ι) F) := rfl

instance transportIntegralEmbedding_local : IsLocalHom (transportIntegralEmbedding ι) where
  map_nonunit x h := by
    have eq : ‖ι (x:F)‖ = 1 := (jetModelBall_isUnit_iff _).mp h
    have ne : (x:F) ≠ 0 := by
      intro he
      simp [he] at eq
    refine isUnit_iff_exists_inv.mpr ⟨⟨(x:F)⁻¹,?_⟩,?_⟩
    · change ‖ι (x:F)⁻¹‖ ≤ 1
      rw [map_inv₀,norm_inv,eq,inv_one]
    · exact Subtype.ext (mul_inv_cancel₀ ne)
#print axioms transportIntegralEmbedding_local
end Q484.Crystal
