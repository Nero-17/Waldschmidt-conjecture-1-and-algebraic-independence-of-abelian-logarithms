import Q484.CrystalFull.JetModelRealMark
import Q484.CrystalFull.JetModelTriple
import Q484.Katz.Entry77FixedSeriesUniform
namespace Q484.Katz
open IsLocalRing Q484.Crystal Q484.Height WeierstrassCurve Q484.CrystalFull
open scoped Classical
variable {K R : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CommRing R]
set_option maxHeartbeats 2300000

theorem entry77FixedMark (e : PowerSeries R →+* K) (bound : ∀ s, ‖e s‖ ≤ 1)
    (J : WeierstrassCurve (PowerSeries R)) (E : WeierstrassCurve K) (he : E = J.map e)
    (P : E.toAffine.Point) (b : K) (x y d : PowerSeries R)
    (hx : e x = affineCoords E.toAffine P false)
    (hy : e y = affineCoords E.toAffine P true) (hd : e d = b-E.a₁/2) :
    ∀ j, ‖jetSectionTriple E P b (RingHom.id K) j‖ ≤ 1 / ‖(12:K)‖ := by
  have h₁ : e J.a₁ = E.a₁ := by rw [he]; rfl
  have h₃ : e J.a₃ = E.a₃ := by rw [he]; rfl
  have h₂ : e J.b₂ = E.b₂ := by rw [he,map_b₂]
  have eq : (fun j => e (jetLongNumerator J.a₁ J.a₃ J.b₂ x y d j) / 12) =
      jetSectionTriple E P b (RingHom.id K) := by
    rw [jetLong_specialize]
    simp only [hx,hy,hd,h₁,h₃,h₂,sub_add_cancel,jetSectionTriple,RingHom.id_apply]
  intro j
  rw [← eq, norm_div]
  exact div_le_div_of_nonneg_right (bound _) (norm_nonneg _)

#print axioms entry77FixedMark
end Q484.Katz
