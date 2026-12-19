import Q484.CrystalFull.JetModelGenericMarked
import Q484.CrystalFull.JetModelSeriesEval
import Q484.CrystalFull.JetSectionEndpoint

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height WeierstrassCurve
variable {R K I : Type*} [CommRing R] [NormedField K] [CharZero K]

theorem jetModelTriple (e : PowerSeries R →+* K) (E : WeierstrassCurve K)
    (a₁ a₃ b₂ : PowerSeries R) (x y d : I → PowerSeries R)
    (ha₁ : e a₁ = E.a₁) (ha₃ : e a₃ = E.a₃) (hb₂ : e b₂ = E.b₂)
    (P : I → E.toAffine.Point) (b : I → K)
    (coords : ∀ j, e (x j) = affineCoords E.toAffine (P j) false ∧
      e (y j) = affineCoords E.toAffine (P j) true ∧ e (d j) = b j-E.a₁/2) :
    jetLongAt e a₁ a₃ b₂ x y d =
      fun t => jetSectionTriple E (P t.1) (b t.1) (RingHom.id K) t.2 := by
  funext t
  obtain ⟨hx,hy,hd⟩ := coords t.1
  simp only [jetLongAt,ha₁,ha₃,hb₂,hx,hy,hd,jetSectionTriple,
    RingHom.id_apply,sub_add_cancel]

end Q484.CrystalFull
