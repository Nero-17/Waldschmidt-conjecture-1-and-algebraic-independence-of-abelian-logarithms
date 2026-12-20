import Q484.Curve.SectionTwelveChartDerivationN7

namespace Q484.Curve
open AlgebraicGeometry CategoryTheory Q484.Geometry Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem sectionTwelveChart23 {F R L : Type} [Field F] [CharZero F]
    [CommRing R] [IsDomain R] [Algebra F R] [NontriviallyNormedField L] [Algebra F L]
    (x : R →ₐ[F] L) (hk : Algebra.trdeg F (FractionRing R) ≤ 1)
    (t : R) (ht : Transcendental F (x t)) (b : R) (hb : b ≠ 0) :
    let U := PrimeSpectrum.basicOpen b
    letI : Algebra F Γ(Spec (.of R), U) := sectionAlgebra (A := Over.mk (chartBase F R)) U
    letI := basicOpenDomain b hb
    let K := FractionRing Γ(Spec (.of R), U)
    ∃ hx : (basicChartPoint x).left (⊥ : PrimeSpectrum L) ∈ U,
      Function.Injective (ambientEval U (basicChartPoint x) hx) ∧
      (∀ r : R, ambientEval U (basicChartPoint x) hx (affineConst U r) = x r) ∧
      Algebra.trdeg F K ≤ 1 ∧ ∃ D : Derivation F K K,
        D (algebraMap Γ(Spec (.of R), U) K (affineConst U t)) = 1 := by
  let U := PrimeSpectrum.basicOpen b
  let X := Over.mk (chartBase F R)
  letI : Algebra F Γ(Spec (.of R), U) := sectionAlgebra (A := X) U
  letI := basicOpenDomain b hb
  have hx : (basicChartPoint x).left (⊥ : PrimeSpectrum L) ∈ U :=
    (map_ne_zero_iff x (generic_affine_point x hk t ht).1).mpr hb
  let g := ambientEval U (basicChartPoint x) hx
  have hg (r : R) : g (affineConst U r) = x r := affineConst_eval x.toRingHom U hx r
  have hK := basicOpenTrdeg F b hb hk
  have h := generic_affine_point g hK (affineConst U t) (by rw [hg]; exact ht)
  exact ⟨hx,h.1,hg,hK,h.2⟩

#print axioms sectionTwelveChart23
end Q484.Curve
