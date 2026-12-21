import Q484.MixedSlots.FirstPeriodSpecialDescent

namespace Q484.MixedSlots
open Q484.Height Q484.Crystal Q484.CrystalFull WeierstrassCurve.Affine

theorem firstPeriodVeluConstant {R K k : Type} [CommRing R] [Field K] [Field k]
    [DecidableEq K] [DecidableEq k] (i : R →+* K) (π : R →+* k)
    (E : WeierstrassCurve K) [E.IsElliptic] (D : WeierstrassCurve k) [D.IsElliptic]
    (r : E.toAffine.Point →+ D.toAffine.Point) (hr : TracePointResidue i π E D r)
    (H : AddSubgroup E.toAffine.Point) [Fintype H] [DecidableEq H]
    (bound : H ≤ killedBy 4900 E.toAffine.Point)
    (good : ∃ e : killedBy 4900 E.toAffine.Point ≃+ killedBy 4900 D.toAffine.Point,
      ∀ x, (e x).val = r x.val) :
    ∃ X₀ : R, i X₀ = ∑ h ∈ Finset.univ.erase (0:H), affineCoords E.toAffine h.val false ∧
      π X₀ = ∑ h ∈ Finset.univ.erase (0:H), affineCoords D.toAffine (r h.val) false := by
  obtain ⟨e,he⟩ := good
  have sep (h : H) (hn : h ≠ 0) : r h.val ≠ 0 := by
    intro hz
    let x : killedBy 4900 E.toAffine.Point := ⟨h.val,bound h.property⟩
    have hx : e x = e 0 := by
      rw [map_zero]
      exact Subtype.ext ((he x).trans hz)
    exact hn (Subtype.ext (congrArg (fun z : killedBy 4900 E.toAffine.Point => z.val)
      (e.injective hx)))
  have con (h : H) : ∃ a : R, h ≠ 0 → i a = affineCoords E.toAffine h.val false ∧
      π a = affineCoords D.toAffine (r h.val) false := by
    by_cases hh : h = 0
    · exact ⟨0,fun hn => (hn hh).elim⟩
    obtain ⟨a,_,ha,_,har,_⟩ := jetSection_coords i π E D r hr _ (sep h hh)
    exact ⟨a,fun _ => ⟨ha,har⟩⟩
  choose c hc using con
  refine ⟨∑ h ∈ Finset.univ.erase (0:H), c h, ?_, ?_⟩
  · rw [map_sum]
    exact Finset.sum_congr rfl fun h hh => (hc h (Finset.mem_erase.mp hh).1).1
  · rw [map_sum]
    exact Finset.sum_congr rfl fun h hh => (hc h (Finset.mem_erase.mp hh).1).2

#print axioms firstPeriodVeluConstant
end Q484.MixedSlots
