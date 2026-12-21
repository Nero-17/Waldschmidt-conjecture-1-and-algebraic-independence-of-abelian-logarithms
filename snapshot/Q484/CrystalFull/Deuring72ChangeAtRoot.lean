import Q484.Crystal.SliceEquations
import Q484.CrystalFull.Deuring72NeronBase

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing WeierstrassCurve

theorem deuring72_change_at_root {A B L k : Type*}
    [CommRing A] [CommRing B] [IsLocalRing B] [Field L] [Field k]
    (C : ValuationSubring L) (ρ : B →+* C) (t : C →+* k)
    (π : ResidueField B →+* k) (comm : t.comp ρ = π.comp (residue B))
    (W : WeierstrassCurve (PowerSeries A)) (T : WeierstrassCurve A)
    (l : Fin 5) (g : PowerSeries A →+* B) (e : VariableChange B)
    (shift : e • W.map g = sliceShift ((T.map PowerSeries.C).map g) l (g PowerSeries.X))
    (origin : e.map (residue B) = 1) :
    (e.map ρ).map t = 1 ∧
    (e.map ρ).map C.toSubring.subtype • ((W.map g).map ρ).map C.toSubring.subtype =
      ((sliceShift ((T.map PowerSeries.C).map g) l (g PowerSeries.X)).map ρ).map
        C.toSubring.subtype := by
  constructor
  · change e.map (t.comp ρ) = 1
    rw [comm]
    change (e.map (residue B)).map π = 1
    rw [origin]
    ext <;> simp [VariableChange.map, VariableChange.one_def]
  · rw [← deuring72_change_base, ← deuring72_change_base, shift]

#print axioms deuring72_change_at_root

end Q484.CrystalFull
