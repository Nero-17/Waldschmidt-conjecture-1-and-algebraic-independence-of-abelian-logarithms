import Q484.Curve.BasicOpenField
import Q484.Curve.BasicOpenAnalytic
import Q484.Curve.GenericAffinePoint

namespace Q484.Curve
open AlgebraicGeometry CategoryTheory Q484.Geometry Q484.Local
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1800000

private theorem rr00ChartField {F S L : Type} [Field F] [CharZero F]
    [CommRing S] [IsDomain S] [Algebra F S] [Field L] [Algebra F L]
    (g : S →ₐ[F] L) (u : S) (v : L) (eq : g u = v)
    (ht : Transcendental F v) (hk : Algebra.trdeg F (FractionRing S) ≤ 1) :
    Algebra.trdeg F (FractionRing S) ≤ 1 ∧
      ∃ D : Derivation F (FractionRing S) (FractionRing S),
        D (algebraMap S (FractionRing S) u) = 1 := by
  subst v
  exact ⟨hk, (generic_affine_point g hk u ht).2⟩

theorem rr00Chart {F R L : Type} [Field F] [CharZero F]
    [CommRing R] [IsDomain R] [Algebra F R] [NontriviallyNormedField L] [Algebra F L]
    (x : R →ₐ[F] L) (hk : Algebra.trdeg F (FractionRing R) ≤ 1)
    (t : R) (ht : Transcendental F (x t)) (b : R) (hb : b ≠ 0) :
    let U := PrimeSpectrum.basicOpen b
    letI : Algebra F Γ(Spec (.of R), U) := sectionAlgebra (A := Over.mk (chartBase F R)) U
    letI := basicOpenDomain b hb
    let K := FractionRing Γ(Spec (.of R), U)
    Algebra.trdeg F K ≤ 1 ∧ ∃ D : Derivation F K K,
      D (algebraMap Γ(Spec (.of R), U) K (affineConst U t)) = 1 := by
  let U := PrimeSpectrum.basicOpen b
  let X := Over.mk (chartBase F R)
  letI : Algebra F Γ(Spec (.of R), U) := sectionAlgebra (A := X) U
  letI := basicOpenDomain b hb
  have hi := (generic_affine_point x hk t ht).1
  have hx : (basicChartPoint x).left (⊥ : PrimeSpectrum L) ∈ U :=
    (map_ne_zero_iff x hi).mpr hb
  let g : Γ(Spec (.of R), U) →ₐ[F] L := ambientEval U (basicChartPoint x) hx
  have hg : g (affineConst U t) = x t := affineConst_eval x.toRingHom U hx t
  exact rr00ChartField (F := F) (S := Γ(Spec (.of R), U)) (L := L) g
    (affineConst U t) (x t) hg ht (basicOpenTrdeg F b hb hk)

#print axioms rr00Chart
end Q484.Curve
