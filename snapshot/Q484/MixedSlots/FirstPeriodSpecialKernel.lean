import Q484.CrystalFull.JetSectionCoords

namespace Q484.MixedSlots
open Q484.Crystal Q484.CrystalFull WeierstrassCurve.Affine
set_option maxHeartbeats 1800000

theorem firstPeriodSpecialKernel {R K k : Type} [CommRing R] [Field K] [Field k]
    [DecidableEq K] [DecidableEq k] (i : R →+* K) (π : R →+* k)
    (E W : WeierstrassCurve K) [E.IsElliptic] [W.IsElliptic]
    (D T : WeierstrassCurve k) [D.IsElliptic] [T.IsElliptic]
    (r : E.toAffine.Point →+ D.toAffine.Point) (s : W.toAffine.Point →+ T.toAffine.Point)
    (hr : TracePointResidue i π E D r) (hs : TracePointResidue i π W T s)
    (sur : Function.Surjective r) (H : AddSubgroup E.toAffine.Point) [Fintype H] [DecidableEq H]
    (sep : ∀ h : H, h ≠ 0 → r h.val ≠ 0)
    (φ : E.toAffine.Point →+ W.toAffine.Point) (hk : φ.ker = H)
    (coords : ∀ P, P ∉ H →
      affineCoords W.toAffine (φ P) false =
        (∑ h : H, affineCoords E.toAffine (P+h.val) false) -
          ∑ h ∈ Finset.univ.erase (0:H), affineCoords E.toAffine h.val false ∧
      affineCoords W.toAffine (φ P) true = ∑ h : H, affineCoords E.toAffine (P+h.val) true)
    (q : D.toAffine.Point →+ T.toAffine.Point) (comm : ∀ P, q (r P) = s (φ P)) :
    q.ker = H.map r := by
  classical
  ext y
  change q y = 0 ↔ y ∈ H.map r
  constructor
  · obtain ⟨P,rfl⟩ := sur y
    intro hz
    by_contra bad
    have hp : P ∉ H := fun h => bad ⟨P,h,rfl⟩
    have nz (h : H) : r (P+h.val) ≠ 0 := by
      rw [map_add]
      intro h0
      exact bad ⟨-h.val,H.neg_mem h.property,(map_neg r _).trans
        (eq_neg_of_add_eq_zero_left h0).symm⟩
    choose x y hx hy _ _ using fun h : H => jetSection_coords i π E D r hr _ (nz h)
    have con (h : H) : ∃ a : R, h ≠ 0 → i a = affineCoords E.toAffine h.val false := by
      by_cases hh : h = 0
      · exact ⟨0,fun hn => (hn hh).elim⟩
      obtain ⟨a,_,ha,_⟩ := jetSection_coords i π E D r hr _ (sep h hh)
      exact ⟨a,fun _ => ha⟩
    choose c hc using con
    rw [comm] at hz
    rcases (TracePointResidue.zero_iff i π hs (φ P)).mp hz with h0 | h0
    · apply hp
      rw [← hk]
      exact h0
    · apply h0
      refine ⟨(∑ h : H, x h) - ∑ h ∈ Finset.univ.erase (0:H), c h,
        ∑ h : H, y h, ?_, ?_⟩
      · rw [map_sub,map_sum,map_sum,(coords P hp).1]
        exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun h _ => hx h)
          (Finset.sum_congr rfl fun h hh => hc h (Finset.mem_erase.mp hh).1)
      · rw [map_sum,(coords P hp).2]
        exact Finset.sum_congr rfl fun h _ => hy h
  · rintro ⟨P,hP,rfl⟩
    have h : φ P = 0 := show P ∈ φ.ker from hk.symm ▸ hP
    rw [comm,h,map_zero]

#print axioms firstPeriodSpecialKernel
end Q484.MixedSlots
