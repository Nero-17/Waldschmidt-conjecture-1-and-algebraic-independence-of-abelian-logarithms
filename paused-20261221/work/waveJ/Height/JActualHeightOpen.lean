import JActualHeightProduct
import JQHeightPreimage
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Q484.Height.SegreChart Q484.AddChange
namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable (K : Type) [Field K] {n : ℕ}
    (p : space (Fin n) K ⟶ Spec (.of K))
    (base : ∀ i : Fin n, (U K i).ι ≫ p = nativeSourceBase K i)
    (ij : Fin n × Fin n)

def actualChartOpen {I : Type} [DecidableEq I] (a j : I) : Prop :=
  ∀ z : PrimeSpectrum (MvPolynomial {i : I // i ≠ a} K),
    ((jaaAffineIso K a).inv ≫ (U K a).ι) z ∈ U K j ↔
      z ∈ PrimeSpectrum.basicOpen (if h : j = a then 1 else X ⟨j,h⟩ :
        MvPolynomial {i : I // i ≠ a} K)

theorem actualChartOpen_self {I : Type} [DecidableEq I] (a : I) :
    actualChartOpen K a a := by
  intro z
  rw [dif_pos rfl, PrimeSpectrum.mem_basicOpen]
  refine ⟨fun _ h => z.isPrime.ne_top ?_, fun _ => ((jaaAffineIso K a).inv z).2⟩
  apply top_unique
  intro r _
  simpa only [mul_one] using z.asIdeal.mul_mem_left r h

theorem actualChartOpen_fst (j : Fin n) (hj : actualChartOpen K ij.1 j)
    (x : (jaaPairOpen p p (U K ij.1) (U K ij.2)).toScheme) :
    pullback.fst p p x.1 ∈ U K j ↔
    (actualProductChart K p base ij).hom x ∈ PrimeSpectrum.basicOpen
      (chartMap K ij.1 ij.2 (chartCoord K ij.1 ij.2 j ij.2)) := by
  change (((jaaPairOpen p p (U K ij.1) (U K ij.2)).ι ≫ pullback.fst p p) x ∈ U K j) ↔ _
  rw [← actualProductChart_fst K p base ij]
  let r := rename (R := K) (Sum.inl : {i : Fin n // i ≠ ij.1} →
    {i : Fin n // i ≠ ij.1} ⊕ {i : Fin n // i ≠ ij.2})
  let z := (actualProductChart K p base ij).hom x
  refine (hj (Spec.map (CommRingCat.ofHom r.toRingHom) z)).trans ?_
  change z ∈ PrimeSpectrum.basicOpen
    (r (if h : j = ij.1 then 1 else X ⟨j,h⟩)) ↔ _
  rw [chartMap_coord]
  by_cases h : j = ij.1 <;> simp [r, h, z]

theorem actualChartOpen_snd (j : Fin n) (hj : actualChartOpen K ij.2 j)
    (x : (jaaPairOpen p p (U K ij.1) (U K ij.2)).toScheme) :
    pullback.snd p p x.1 ∈ U K j ↔
    (actualProductChart K p base ij).hom x ∈ PrimeSpectrum.basicOpen
      (chartMap K ij.1 ij.2 (chartCoord K ij.1 ij.2 ij.1 j)) := by
  change (((jaaPairOpen p p (U K ij.1) (U K ij.2)).ι ≫ pullback.snd p p) x ∈ U K j) ↔ _
  rw [← actualProductChart_snd K p base ij]
  let r := rename (R := K) (Sum.inr : {i : Fin n // i ≠ ij.2} →
    {i : Fin n // i ≠ ij.1} ⊕ {i : Fin n // i ≠ ij.2})
  let z := (actualProductChart K p base ij).hom x
  refine (hj (Spec.map (CommRingCat.ofHom r.toRingHom) z)).trans ?_
  change z ∈ PrimeSpectrum.basicOpen
    (r (if h : j = ij.2 then 1 else X ⟨j,h⟩)) ↔ _
  rw [chartMap_coord]
  by_cases h : j = ij.2 <;> simp [r, h, z]

end Q484.Projection.ProjectiveChart
