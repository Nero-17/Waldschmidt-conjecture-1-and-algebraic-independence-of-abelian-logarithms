import Q484.CrystalFull.JetSectionCoords
import Q484.MixedSlots.FirstPeriodVeluKernelEquiv

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve.Affine

theorem firstDeuringRealVeluIntegral23
    {O L k : Type} [CommRing O] [Field L] [Field k] [DecidableEq L] [DecidableEq k]
    (ι : O →+* L) (red : O →+* k)
    (W : WeierstrassCurve L) (D : WeierstrassCurve k) [W.IsElliptic] [D.IsElliptic]
    (r : W.toAffine.Point →+ D.toAffine.Point)
    (hr : TracePointResidue ι red W D r)
    (good : ∃ e : killedBy 4900 W.toAffine.Point ≃+ killedBy 4900 D.toAffine.Point,
      ∀ x, (e x).val = r x.val)
    (P : W.toAffine.Point) (torsion : (4900 : ℕ) • P = 0) (hne : P ≠ 0) :
    ∃ x : O, ι x = affineCoords W.toAffine P false ∧
      red x = affineCoords D.toAffine (r P) false := by
  obtain ⟨e, he⟩ := good
  have nonzero : r P ≠ 0 := by
    intro h
    let u : killedBy 4900 W.toAffine.Point := ⟨P, torsion⟩
    have eq : e u = 0 := Subtype.ext ((he u).trans h)
    have hz : u = 0 := e.injective (eq.trans (map_zero e).symm)
    exact hne (congrArg Subtype.val hz)
  obtain ⟨x, _, hx, _, hred, _⟩ := jetSection_coords ι red W D r hr P nonzero
  exact ⟨x, hx, hred⟩

#print axioms firstDeuringRealVeluIntegral23
end Q484.Crystal.NeroFirstCopy
