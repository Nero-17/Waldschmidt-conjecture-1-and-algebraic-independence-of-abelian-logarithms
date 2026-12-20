import Q484.Curve.BasicOpenField
import Q484.Curve.BasicOpenAnalytic
import Q484.Curve.GenericAffinePoint

namespace Q484.Curve
open AlgebraicGeometry CategoryTheory Q484.Geometry Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem rr00SectionDerivation {F S T : Type} [Field F] [CharZero F]
    [CommRing S] [IsDomain S] [Algebra F S] [Field T] [Algebra F T]
    (g : S →ₐ[F] T) (hi : Function.Injective g) (u : S)
    (ht : Transcendental F (g u)) :
    ∃ D : Derivation F (FractionRing S) (FractionRing S),
      D (algebraMap S (FractionRing S) u) = 1 := by
  let φ : FractionRing S →ₐ[F] T := IsFractionRing.liftAlgHom (g := g) hi
  apply transcendental_field_derivation_unrestricted
  intro h
  apply ht
  have hp := h.algHom φ
  simpa [φ] using hp

theorem rr00ChartIso {F R L : Type} [Field F] [CharZero F]
    [CommRing R] [IsDomain R] [Algebra F R] [NontriviallyNormedField L] [Algebra F L]
    (w : R →ₐ[F] L) (hk : Algebra.trdeg F (FractionRing R) ≤ 1)
    (t : R) (ht : Transcendental F (w t)) (b : R) (hb : b ≠ 0) :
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
  let j := algebraMap R (FractionRing R)
  have hj : Function.Injective j := IsFractionRing.injective R _
  let x : Over.mk (fieldSpecMap F (FractionRing R)) ⟶ X :=
    Over.homMk (Spec.map (CommRingCat.ofHom j)) (by
      change Spec.map (CommRingCat.ofHom j) ≫ chartBase F R = fieldSpecMap F (FractionRing R)
      rw [chartBase,← Spec.map_comp,fieldSpecMap]
      apply congrArg Spec.map
      ext a
      exact (IsScalarTower.algebraMap_apply F R (FractionRing R) a).symm)
  have hx : x.left (⊥ : PrimeSpectrum (FractionRing R)) ∈ U :=
    (map_ne_zero_iff j hj).mpr hb
  let g := ambientEval U x hx
  have hg (a : R) : g (affineConst U a) = j a := affineConst_eval j U hx a
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro t ht
    obtain ⟨n,a,ha⟩ := principal_section_fraction b t
    have hzero : a = 0 := by
      apply hj
      rw [← hg,ha,map_mul,ht,mul_zero,map_zero]
    have h0 : affineConst U (0 : R) = 0 := by unfold affineConst; rw [map_zero]
    rw [hzero,h0] at ha
    exact (mul_eq_zero.mp ha.symm).resolve_left (pow_ne_zero _ (principal_section_unit b).ne_zero)
  letI : IsDomain Γ(X.left, U) := basicOpenDomain b hb
  letI : Algebra F Γ(X.left, U) := sectionAlgebra (A := X) U
  have htr : Transcendental F (j t) := by
    obtain ⟨e, he⟩ := affine_transcendental_embedding (FractionRing R) w hk t ht
    intro h
    apply ht
    rw [he t]
    exact h.algHom e
  have hgt : Transcendental F (g (affineConst U t)) := by
    rw [hg]
    exact htr
  exact ⟨basicOpenTrdeg F b hb hk, rr00SectionDerivation g hi (affineConst U t) hgt⟩

#print axioms rr00ChartIso
end Q484.Curve
