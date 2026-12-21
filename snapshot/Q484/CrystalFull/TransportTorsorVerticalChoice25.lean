import Q484.CrystalFull.TransportAvoidKernelTranslate
import Q484.Crystal.TraceGermPullback
import Q484.Crystal.InfPoints

namespace Q484.Crystal
open Q484.CrystalFull Filter WeierstrassCurve.Affine
set_option maxHeartbeats 1600000

theorem transport_torsor_vertical_choice25 {k K : Type*} [Field k] [Field K]
    [DecidableEq k] [DecidableEq K] [Infinite k] [IsAlgClosed k]
    {D U : WeierstrassCurve k} [D.IsElliptic] [U.IsElliptic]
    {E T : WeierstrassCurve K} [E.IsElliptic] [T.IsElliptic]
    (β : D.toAffine.Point →+ U.toAffine.Point)
    (good : D.toAffine.Point → Prop)
    (hg : ∀ᶠ q in cofinite, good q ∧ q ≠ 0 ∧ β q ≠ 0)
    (φ : E.toAffine.Point →+ T.toAffine.Point)
    (red : E.toAffine.Point →+ D.toAffine.Point)
    (red' : T.toAffine.Point →+ U.toAffine.Point)
    (surj : Function.Surjective red) (compat : ∀ z, red' (φ z) = β (red z)) :
    ∃ Q q, red Q = q ∧ red' (-φ Q) = -β q ∧ Q ≠ 0 ∧ -φ Q ≠ 0 ∧
      q ≠ 0 ∧ β q ≠ 0 ∧
      affineCoords U.toAffine (β q) true ≠ affineCoords U.toAffine (-β q) true ∧ good q := by
  letI := infinite_affine_points D.toAffine
  have fin : Set.Finite (β.ker : Set D.toAffine.Point) :=
    (eventually_cofinite.mp hg).subset (fun x hx h => h.2.2 hx)
  letI : Finite β.ker := fin
  obtain ⟨q,⟨hq,hz,hβ⟩,_,hne,_⟩ :=
    (hg.and ((trace_kernel_cofinite β).eventually (transport_vertical_distinct U))).exists
  obtain ⟨Q,hQ⟩ := surj q
  have hu : red' (-φ Q) = -β q := by rw [map_neg,compat,hQ]
  refine ⟨Q,q,hQ,hu,?_,?_,hz,hβ,hne,hq⟩
  · intro h
    apply hz
    rw [← hQ,h,map_zero]
  · intro h
    apply neg_ne_zero.mpr hβ
    rw [← hu,h,map_zero]

#print axioms transport_torsor_vertical_choice25
end Q484.Crystal
