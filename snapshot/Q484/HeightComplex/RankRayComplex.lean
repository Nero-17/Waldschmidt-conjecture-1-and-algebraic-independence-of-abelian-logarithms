import Q484.Height.BernardiEntire
import Q484.Height.BernardiComplexUnique
import Q484.Height.BernardiBaseChange

namespace Q484.HeightComplex
open PowerSeries Q484.Signed Q484.Height Filter Topology
noncomputable section

def rayLeft {R : Type*} [CommRing R] (s v : PowerSeries R) (a b : R) :=
  rescale (a+b) s * rescale a v * rescale b v +
  rescale a s * rescale b s * rescale (a+b) (derivative v)

def rayRight {R : Type*} [CommRing R] (s v : PowerSeries R) (a b : R) :=
  (rescale a (derivative s) * rescale b s + rescale a s * rescale b (derivative s)) *
    rescale (a+b) v +
  rescale a s * rescale b s * (rescale 0 (derivative v) * rescale (a+b) v)

theorem rayMap {R T : Type*} [CommRing R] [CommRing T] (φ : R →+* T)
    (s v : PowerSeries R) (a b : R) :
    PowerSeries.map φ (rayLeft s v a b - rayRight s v a b) =
      rayLeft (PowerSeries.map φ s) (PowerSeries.map φ v) (φ a) (φ b) -
      rayRight (PowerSeries.map φ s) (PowerSeries.map φ v) (φ a) (φ b) := by
  simp only [rayLeft,rayRight,map_sub,map_add,map_mul,bernardi_map_rescale,
    bernardi_map_derivative,map_zero]

theorem rayComplex (s v : PowerSeries ℂ) (S V : ℂ → ℂ)
    (hs : ∀ w, SeriesValue w s (S w) ∧ SeriesValue w (derivative s) (deriv S w))
    (hv : ∀ w, SeriesValue w v (V w) ∧ SeriesValue w (derivative v) (deriv V w))
    (eq : ∀ z q, S (z+q)*V z*V q =
      (deriv S z*S q + S z*deriv S q)*V (z+q) +
      S z*S q*(deriv V 0*V (z+q)-deriv V (z+q))) (a b : ℂ) :
    rayLeft s v a b = rayRight s v a b := by
  apply bernardi_complex_unique_of_exists
  apply Eventually.of_forall
  intro x
  have A (c : ℂ) := bernardi_entire_rescale_value (hs (c*x)).1
  have B (c : ℂ) := bernardi_entire_rescale_value (hs (c*x)).2
  have D (c : ℂ) := bernardi_entire_rescale_value (hv (c*x)).1
  have E (c : ℂ) := bernardi_entire_rescale_value (hv (c*x)).2
  refine ⟨_, (((A (a+b)).mul (D a)).mul (D b)).add (((A a).mul (A b)).mul (E (a+b))), ?_⟩
  have H := ((((B a).mul (A b)).add ((A a).mul (B b))).mul (D (a+b))).add
    (((A a).mul (A b)).mul ((E 0).mul (D (a+b))))
  rw [zero_mul] at H
  unfold rayRight
  convert H using 1
  rw [add_mul a b x]
  linear_combination eq (a*x) (b*x)

#print axioms rayComplex
end
end Q484.HeightComplex

