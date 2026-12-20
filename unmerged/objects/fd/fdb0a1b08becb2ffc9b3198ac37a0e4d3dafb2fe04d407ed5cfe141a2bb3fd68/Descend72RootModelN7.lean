import Q484.CrystalFull.Deuring72ChangeAtRoot
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing WeierstrassCurve

theorem descend72RootModelN7 {A B L k : Type*}
    [CommRing A] [CommRing B] [IsLocalRing B] [Field L] [Field k]
    (C : ValuationSubring L) (ρ : B →+* C) (t : C →+* k) [IsLocalHom t]
    (π : ResidueField B →+* k) (comm : t.comp ρ = π.comp (residue B))
    (W : WeierstrassCurve (PowerSeries A)) (T : WeierstrassCurve A)
    (l : Fin 5) (g : PowerSeries A →+* B) (e : VariableChange B)
    (shift : e • W.map g = sliceShift ((T.map PowerSeries.C).map g) l (g PowerSeries.X))
    (origin : e.map (residue B) = 1)
    (U N : WeierstrassCurve C) (Y : WeierstrassCurve k) [Y.IsElliptic]
    (src : U = (sliceShift ((T.map PowerSeries.C).map g) l (g PowerSeries.X)).map ρ)
    (tgt : N = (W.map g).map ρ) (sy : U.map t = Y) :
    U.IsElliptic ∧ N.IsElliptic ∧ N.map t = Y ∧ (e.map ρ).map t = 1 ∧ e.map ρ • N = U := by
  have ht := (deuring72_change_at_root C ρ t π comm W T l g e shift origin).1
  have he : e.map ρ • N = U := by rw [tgt, ← deuring72_change_base,shift,src]
  have sd : N.map t = Y := by
    rw [← sy,← he,deuring72_change_base,ht,one_smul]
  have good (E : WeierstrassCurve C) (h : E.map t = Y) : E.IsElliptic := by
    constructor
    apply isUnit_of_map_unit t
    rw [← map_Δ,h]
    exact Y.isUnit_Δ
  exact ⟨good U sy,good N sd,sd,ht,he⟩

#print axioms descend72RootModelN7
end Q484.CrystalFull
