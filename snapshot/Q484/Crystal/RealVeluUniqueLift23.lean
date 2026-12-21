import Q484.Crystal.RealVeluIntegral23

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve.Affine

theorem firstDeuringRealVeluUniqueLift23 {G D : Type} [AddCommGroup G] [AddCommGroup D]
    (r : G →+ D)
    (good : ∃ e : killedBy 4900 G ≃+ killedBy 4900 D, ∀ x, (e x).val = r x.val)
    (x : G) (hx : (4900 : ℕ) • x = 0) (hne : x ≠ 0) :
    r x ≠ 0 ∧ r (-x) = -(r x) ∧
    (∀ y : G, (4900 : ℕ) • y = 0 → r y = r x → y = x) ∧
    (∀ y : G, (4900 : ℕ) • y = 0 → r y = -(r x) → y = -x) := by
  obtain ⟨e, he⟩ := good
  have unique (y : G) (hy : (4900 : ℕ) • y = 0) (h : r y = r x) : y = x := by
    let u : killedBy 4900 G := ⟨y,hy⟩
    let v : killedBy 4900 G := ⟨x,hx⟩
    have eq : e u = e v := Subtype.ext ((he u).trans (h.trans (he v).symm))
    exact congrArg (fun t : killedBy 4900 G => t.val) (e.injective eq)
  refine ⟨fun h => hne (unique 0 (smul_zero _) ((map_zero r).trans h.symm)).symm,
    map_neg r x, unique, ?_⟩
  intro y hy h
  have eq : -y = x := unique (-y) (by rw [smul_neg, hy, neg_zero])
    (by rw [map_neg, h, neg_neg])
  exact (neg_neg y).symm.trans (congrArg Neg.neg eq)

theorem firstDeuringRealVeluUniqueLiftTerm23
    {O L k : Type} [CommRing O] [Field L] [Field k] [DecidableEq L] [DecidableEq k]
    (ι : O →+* L) (red : O →+* k)
    (W : WeierstrassCurve L) (D : WeierstrassCurve k) [W.IsElliptic] [D.IsElliptic]
    (r : W.toAffine.Point →+ D.toAffine.Point)
    (hr : TracePointResidue ι red W D r)
    (good : ∃ e : killedBy 4900 W.toAffine.Point ≃+ killedBy 4900 D.toAffine.Point,
      ∀ x, (e x).val = r x.val)
    (H : Fin 4 → AddSubgroup W.toAffine.Point)
    (torsion : ∀ j, ∀ P ∈ H j, (4900 : ℕ) • P = 0)
    (j : Fin 4) [Fintype (H j)] [DecidableEq (H j)]
    (x : H j) (hx : x ∈ Finset.univ.erase (0 : H j)) :
    r x.val ≠ 0 ∧ r (-x.val) = -(r x.val) ∧
    (∀ y, (4900 : ℕ) • y = 0 → r y = r x.val → y = x.val) ∧
    (∀ y, (4900 : ℕ) • y = 0 → r y = -(r x.val) → y = -x.val) ∧
    ∃ t : O, ι t = affineCoords W.toAffine x.val false ∧
      red t = affineCoords D.toAffine (r x.val) false := by
  have hn : x.val ≠ 0 := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
  have ht := torsion j x.val x.property
  obtain ⟨nz, neg, one, opposite⟩ := firstDeuringRealVeluUniqueLift23 r good x.val ht hn
  exact ⟨nz, neg, one, opposite, firstDeuringRealVeluIntegral23 ι red W D r hr good x.val ht hn⟩

#print axioms firstDeuringRealVeluUniqueLift23
#print axioms firstDeuringRealVeluUniqueLiftTerm23
end Q484.Crystal.NeroFirstCopy
