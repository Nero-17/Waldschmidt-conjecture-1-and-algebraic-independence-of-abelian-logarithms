import JABHeightPreimage
import JAAHeightOpenPull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Q484.Height.SegreChart Q484.AddChange
namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable (K : Type) [Field K] {n : ℕ}
    {S : Scheme.{0}} (p : space (Fin n) K ⟶ S)

theorem nativeSegreFromLocalProducts
    (e : ∀ ij : Fin n × Fin n,
      (jointPivotOpen (pullback.fst p p) (pullback.snd p p) ij).toScheme ≅
        Spec (.of (MvPolynomial
          ({u : Fin n // u ≠ ij.1} ⊕ {v : Fin n // v ≠ ij.2}) K)))
    (s : pullback p p ⟶ space (Fin n × Fin n) K)
    (hprod : ∀ q ij : Fin n × Fin n, ij ≠ q →
      ∀ y : (jointPivotOpen (pullback.fst p p) (pullback.snd p p) q).toScheme,
      ∃ u v : MvPolynomial ({i : Fin n // i ≠ q.1} ⊕ {j : Fin n // j ≠ q.2}) K,
        (((e q).hom ≫ chartSpec K q.1 q.2 ≫
          Spec.map (CommRingCat.ofHom (jyChartEquiv K q).symm.toRingHom) ≫
          (standardChartIso K q).inv ≫ (U K q).ι) y ∈ U K ij ↔
          u * v ∉ ((e q).hom y).asIdeal) ∧
        (pullback.fst p p y.1 ∈ U K ij.1 ↔ u ∉ ((e q).hom y).asIdeal) ∧
        (pullback.snd p p y.1 ∈ U K ij.2 ↔ v ∉ ((e q).hom y).asIdeal))
    (hs : ∀ ij, (jointPivotOpen (pullback.fst p p) (pullback.snd p p) ij).ι ≫ s =
      (e ij).hom ≫ chartSpec K ij.1 ij.2 ≫
        Spec.map (CommRingCat.ofHom (jyChartEquiv K ij).symm.toRingHom) ≫
        (standardChartIso K ij).inv ≫ (U K ij).ι) :
    IsClosedImmersion s := by
  refine jabSegreFromPreimage K p e s ?_ hs
  intro ij
  apply jointPivotPreimage (pullback.fst p p) (pullback.snd p p) s ij
  intro q x hx
  let y : (jointPivotOpen (pullback.fst p p) (pullback.snd p p) q).toScheme := ⟨x, hx⟩
  change ((jointPivotOpen (pullback.fst p p) (pullback.snd p p) q).ι ≫ s) y ∈ U K ij ↔
    pullback.fst p p y.1 ∈ U K ij.1 ∧ pullback.snd p p y.1 ∈ U K ij.2
  rw [hs q]
  by_cases h : ij = q
  · subst ij
    exact ⟨fun _ => hx, fun _ =>
      (((e q).hom ≫ chartSpec K q.1 q.2 ≫
        Spec.map (CommRingCat.ofHom (jyChartEquiv K q).symm.toRingHom) ≫
        (standardChartIso K q).inv) y).2⟩
  obtain ⟨u, v, huv, hu, hv⟩ := hprod q ij h y
  rw [huv, hu, hv]
  constructor
  · intro hmul
    exact ⟨fun hmem => hmul (((e q).hom y).asIdeal.mul_mem_right v hmem),
      fun hmem => hmul (((e q).hom y).asIdeal.mul_mem_left u hmem)⟩
  · rintro ⟨hu', hv'⟩ hmul
    exact (((e q).hom y).isPrime.mem_or_mem hmul).elim hu' hv'
end Q484.Projection.ProjectiveChart
