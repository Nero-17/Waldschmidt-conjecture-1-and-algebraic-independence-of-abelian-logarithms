import Mathlib

namespace Q484.Curve

open Polynomial

/-- A cleared relation whose constant term is a nonzero polynomial in
the transcendental coordinate excludes a zero at the given point. -/
theorem n7_chart_nonzero_of_cleared_relation
    {F S L : Type*} [Field F] [CommRing S] [Field L] [Algebra F S] [Algebra F L]
    (x : S →ₐ[F] L) (t : S) (ht : Transcendental F (x t))
    (u v : S) (P : F[X]) (hP : P ≠ 0) (h : aeval t P = u * v) :
    x u ≠ 0 := by
  intro hu
  have he : aeval (x t) P = 0 := by
    have hp : (x.comp (aeval t)) = (aeval (x t) : F[X] →ₐ[F] L) := by
      ext
      simp
    rw [← hp, AlgHom.comp_apply, h, map_mul, hu, zero_mul]
  exact ht ⟨P, hP, he⟩

end Q484.Curve
