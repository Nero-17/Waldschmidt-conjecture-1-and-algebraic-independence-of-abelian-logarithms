import JActualHeightIntegralChart
namespace Q484.Crystal
open MvPolynomial
variable {R L J K : Type*} [CommRing R] [IsLocalRing R] [Field L]

theorem actualUnitChart (d : J → R) (hd : Ideal.span (Set.range d) = ⊤) :
    ∃ j, IsUnit (d j) := by
  by_contra h
  have hle : Ideal.span (Set.range d) ≤ IsLocalRing.maximalIdeal R := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change ¬ IsUnit (d j)
    exact fun hj => h ⟨j, hj⟩
  rw [hd] at hle
  have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := hle (by simp)
  change ¬ IsUnit (1 : R) at h1
  exact h1 isUnit_one

theorem actualFixedChartReduction (ι : R →+* L) (inj : Function.Injective ι)
    (I : Ideal R) (x : Bool → R)
    (U : J → Bool → MvPolynomial Bool R) (V : K → Bool → MvPolynomial Bool R)
    (hu : Ideal.span (Set.range fun j => eval x (U j true)) = ⊤)
    (hv : Ideal.span (Set.range fun k => eval x (V k true)) = ⊤)
    (cross : ∀ j k, ι (eval x (U j false)) * ι (eval x (V k true)) =
      ι (eval x (V k false)) * ι (eval x (U j true))) :
    ∃ j k, ∀ m : ℕ, let f := Ideal.Quotient.mk (I ^ m)
      ∃ (hb : IsUnit (f (eval x (U j true)))) (hd : IsUnit (f (eval x (V k true)))),
        f (eval x (U j false)) * ↑(hb.unit⁻¹) =
        f (eval x (V k false)) * ↑(hd.unit⁻¹) := by
  obtain ⟨j,hj⟩ := actualUnitChart _ hu
  obtain ⟨k,hk⟩ := actualUnitChart _ hv
  refine ⟨j,k,?_⟩
  intro m f
  exact ⟨hj.map f,hk.map f,actualIntegralChartReduction ι inj I m x (U j) (V k)
    (cross j k) (hj.map f) (hk.map f)⟩
end Q484.Crystal
