import Q484.CMGrid25.ModelCoeffs
import Q484.Signed.CMFibreActualImage

namespace Q484.Signed
open Q484.Crystal Q484.Height Q484.JointCrystal Filter
open scoped Classical

set_option maxHeartbeats 3000000 in
theorem cm_isog_coeffs {K : Type} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (V E : WeierstrassCurve K) [V.IsElliptic] [E.IsElliptic]
    (F : Subfield K) [IsAlgClosed F] (f : SigmaBernardiIsogeny V E F)
    (h1 : V.a₁ = 0) (h3 : V.a₃ = 0) (ha : V.a₂ ∈ F) (hb : V.a₄ ∈ F) (hc : V.a₆ ∈ F)
    (h1' : E.a₁ = 0) (h3' : E.a₃ = 0) (ha' : E.a₂ ∈ F) :
    E.a₄ ∈ F ∧ E.a₆ ∈ F := by
  letI := f.kernel
  have many (c : K) : ∃ P : E.toAffine.Point, P ≠ 0 ∧
      affineCoords E.toAffine P false ≠ c ∧ ∀ b, affineCoords E.toAffine P b ∈ F := by
    obtain ⟨Q, ⟨nq, off, _⟩, hq⟩ := cm_fibre_many V F h1 h3 ha hb hc
      ((trace_kernel_cofinite f.φ).eventually (trace_no_two_torsion E.toAffine c))
    exact ⟨f.φ Q,nq,off,cm_fibre_image V F E h1 h3 ha hb hc h1' h3' ha' f Q hq⟩
  obtain ⟨P,np,_,hp⟩ := many 0
  obtain ⟨Q,nq,off,hq⟩ := many (affineCoords E.toAffine P false)
  exact cm_coeffs_mem E F ha' h1' h3' Q P hq hp nq np off

end Q484.Signed
