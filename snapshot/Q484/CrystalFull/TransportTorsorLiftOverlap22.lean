import Q484.CrystalFull.TransportTorsorLift22
import Q484.Crystal.TraceTransportScalarRings
import Q484.Crystal.TraceTransportOpen
import Q484.Crystal.PDTaylor

namespace Q484.CrystalFull
open Q484.Crystal
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

theorem torsorLiftOverlap22 (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    {I : Ideal A} (d : DividedPowers I) {N : ℕ} (pos : 0 < N) (hs : (N : A) = 0)
    (f : pdAffineIntersection W →ₐ[R] A ⧸ I) :
    ∃ F : pdAffineIntersection W →ₐ[R] A, (Ideal.Quotient.mkₐ R I).comp F = f := by
  have nil : ∀ z ∈ I, IsNilpotent z := by
    intro z hz
    refine ⟨N,pd_nilpotent d hz (p := N) (a := 1) ?_ ?_⟩
    · rw [pow_one,hs]
    · rw [pow_one]
      exact Nat.dvd_factorial pos le_rfl
  let i := IsScalarTower.toAlgHom R W.CoordinateRing (pdAffineIntersection W)
  obtain ⟨g,hg⟩ := torsorLift22 W I nil (f.comp i)
  let y := AdjoinRoot.root W.polynomial
  have unit : IsUnit (i y) := IsLocalization.map_units (pdAffineIntersection W)
    (⟨_,1,pow_one _⟩ : Submonoid.powers y)
  have red (x : W.CoordinateRing) : Ideal.Quotient.mk I (g x) = f (i x) :=
    DFunLike.congr_fun hg x
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp (unit.map f)
  obtain ⟨z,hz,_⟩ := trace_transport_open_lift I nil (g y) w (by rw [red]; exact hw)
  have hu : IsUnit (g y) := isUnit_iff_exists_inv.mpr ⟨z,hz⟩
  let F : pdAffineIntersection W →ₐ[R] A := IsLocalization.Away.liftAlgHom _ hu
  refine ⟨F,?_⟩
  apply IsLocalization.algHom_ext (Submonoid.powers y)
  apply AlgHom.ext
  intro x
  change Ideal.Quotient.mk I (F (algebraMap W.CoordinateRing (pdAffineIntersection W) x)) = f (i x)
  have e : F (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = g x := by
    simp [F]
  rw [e,red]

#print axioms torsorLiftOverlap22
end Q484.CrystalFull
