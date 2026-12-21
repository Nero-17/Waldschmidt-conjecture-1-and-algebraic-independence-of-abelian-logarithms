import JQNSevenFraction
namespace Q484.Curve
variable {F S L : Type} [Field F] [CommRing S] [IsDomain S]
  [Field L] [Algebra F S] [Algebra F L]
  {ι κ ν : Type} [Fintype ν] [DecidableEq ν]
theorem n7_hit_fraction_minor_det
    (x : S →ₐ[F] L) (t : S) (ht : Transcendental F (x t))
    (h : Algebra.trdeg F S ≤ 1)
    (A : Matrix ι κ (FractionRing S)) (r : ν → ι) (c : ν → κ) :
    n7_hit_fraction x t ht h (A.submatrix r c).det =
      ((A.map (n7_hit_fraction x t ht h)).submatrix r c).det := by
  exact RingHom.map_det (n7_hit_fraction x t ht h) (A.submatrix r c)
theorem n7_hit_fraction_minor_det_ne_zero_iff
    (x : S →ₐ[F] L) (t : S) (ht : Transcendental F (x t))
    (h : Algebra.trdeg F S ≤ 1)
    (A : Matrix ι κ (FractionRing S)) (r : ν → ι) (c : ν → κ) :
    ((A.map (n7_hit_fraction x t ht h)).submatrix r c).det ≠ 0 ↔
      (A.submatrix r c).det ≠ 0 := by
  rw [← n7_hit_fraction_minor_det x t ht h A r c]
  constructor
  · intro hn hz
    exact hn (by rw [hz, map_zero])
  · intro hn hz
    apply hn
    apply (n7_hit_fraction x t ht h).injective
    rw [hz, map_zero]
end Q484.Curve
