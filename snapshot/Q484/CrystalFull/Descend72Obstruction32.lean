import Q484.Crystal.SliceDegree

namespace Q484.CrystalFull
open Q484.Crystal PowerSeries IsLocalRing WeierstrassCurve

theorem descend72Obstruction32 {A L O : Type*} [CommRing A] [IsLocalRing A]
    [Field L] [Ring O] (T : WeierstrassCurve A)
    (W : WeierstrassCurve (PowerSeries A)) (l : Fin 5)
    (f : PowerSeries (ResidueField A) →+* L)
    (E : WeierstrassCurve L)
    (hE : ((sliceLine (T.map (residue A)) l).map Polynomial.coeToPowerSeries.ringHom).map f = E)
    (Hom : WeierstrassCurve L → Type*) (deg : ∀ U, Hom U → ℤ)
    (post : ∀ U (e : VariableChange L), Hom U → Hom (e • U))
    (iso_degree : ∀ U e q, deg (e • U) (post U e q) = deg U q)
    (act : O → Hom E) (full : Function.Surjective act)
    (scalar : ∀ x : O, ∃ m : ℤ, x = (m : O))
    (square : ∀ m : ℤ, deg E (act (m : O)) = m ^ 2)
    (q : Hom ((W.map (PowerSeries.map (residue A))).map f))
    (nonsquare : ∀ m : ℤ, m ^ 2 ≠ deg _ q) :
    ∀ v : Fin 5 → PowerSeries (ResidueField A),
      (∀ j, constantCoeff (v j) = 0) →
      ∀ hu : IsUnit (1 + v 0), sliceChange v hu • W.map (PowerSeries.map (residue A)) =
        sliceShift ((T.map C).map (PowerSeries.map (residue A))) l PowerSeries.X → False := by
  intro v _ hu eq
  apply degree_obstruction E _ Hom deg post iso_degree act full scalar square q nonsquare
    ((sliceChange v hu).map f)
  rw [WeierstrassCurve.map_variableChange, eq]
  rw [← slice_shift_residue] at hE
  rw [sliceShift_map, PowerSeries.map_X] at hE
  exact hE

#print axioms descend72Obstruction32
end Q484.CrystalFull
