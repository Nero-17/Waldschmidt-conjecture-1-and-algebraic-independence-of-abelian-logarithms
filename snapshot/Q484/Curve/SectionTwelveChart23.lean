import Q484.Curve.SectionTwelveChartDerivationN7

namespace Q484.Curve
open AlgebraicGeometry CategoryTheory Q484.Geometry Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem sectionTwelveEvalInjective23 {R L : Type} [CommRing R] [IsDomain R] [Field L]
    (b : R) (hb : b ≠ 0) (x : R →+* L) (hi : Function.Injective x)
    (g : Γ(Spec (.of R), PrimeSpectrum.basicOpen b) →+* L)
    (hg : ∀ r : R, g (affineConst (PrimeSpectrum.basicOpen b) r) = x r) :
    Function.Injective g := by
  apply (injective_iff_map_eq_zero g).mpr
  intro s hs
  obtain ⟨n,a,ha⟩ := principal_section_fraction b s
  have hzero : a = 0 := by
    apply hi
    rw [← hg,ha,map_mul,hs,mul_zero,map_zero]
  have h0 : affineConst (PrimeSpectrum.basicOpen b) (0 : R) = 0 := by unfold affineConst; rw [map_zero]
  rw [hzero,h0] at ha
  letI := basicOpenDomain b hb
  exact (mul_eq_zero.mp ha.symm).resolve_left (pow_ne_zero _ (principal_section_unit b).ne_zero)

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
  letI : Algebra F Γ((Over.mk (chartBase F R)).left, U) :=
    sectionAlgebra (A := Over.mk (chartBase F R)) U
  have hx : (basicChartPoint x).left (⊥ : PrimeSpectrum L) ∈ U :=
    (map_ne_zero_iff x (generic_affine_point x hk t ht).1).mpr hb
  let g := ambientEval U (basicChartPoint x) hx
  have hg (r : R) : g (affineConst U r) = x r := affineConst_eval x.toRingHom U hx r
  exact ⟨hx, sectionTwelveEvalInjective23 b hb x.toRingHom
    (generic_affine_point x hk t ht).1 g.toRingHom hg, hg, sectionTwelveChartDerivationN7 x hk t ht b hb⟩

#print axioms sectionTwelveChart23
end Q484.Curve
