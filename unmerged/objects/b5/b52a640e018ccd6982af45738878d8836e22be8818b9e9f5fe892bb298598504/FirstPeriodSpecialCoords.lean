import Q484.MixedSlots.FirstPeriodSpecialKernel
import Q484.Height.VectorTorsion

namespace Q484.MixedSlots
open Q484.Crystal Q484.CrystalFull WeierstrassCurve.Affine
set_option maxHeartbeats 1800000

theorem firstPeriodSpecialCoords {R K k : Type} [CommRing R] [Field K] [Field k]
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
    (q : D.toAffine.Point →+ T.toAffine.Point) (comm : ∀ P, q (r P) = s (φ P))
    (y : D.toAffine.Point) (hy : y ∉ H.map r) :
    affineCoords T.toAffine (q y) false =
      (∑ h : H, affineCoords D.toAffine (y+r h.val) false) -
        ∑ h ∈ Finset.univ.erase (0:H), affineCoords D.toAffine (r h.val) false ∧
    affineCoords T.toAffine (q y) true = ∑ h : H, affineCoords D.toAffine (y+r h.val) true := by
  classical
  have readPoint (P : W.toAffine.Point) (hp : P ≠ 0) (x y : R)
      (hx : i x = affineCoords W.toAffine P false)
      (hy : i y = affineCoords W.toAffine P true) :
      ∃ h, s P = .some (π x) (π y) h := by
    cases P with
    | zero => exact (hp rfl).elim
    | some u v h =>
      change i x = u at hx
      change i y = v at hy
      subst u
      subst v
      exact hs.integral x y h
  have con (h : H) : ∃ a : R, h ≠ 0 → i a = affineCoords E.toAffine h.val false ∧ π a = affineCoords D.toAffine (r h.val) false := by
    by_cases hh : h = 0
    · exact ⟨0,fun hn => (hn hh).elim⟩
    obtain ⟨a,_,ha,_,har,_⟩ := jetSection_coords i π E D r hr _ (sep h hh)
    exact ⟨a,fun _ => ⟨ha,har⟩⟩
  choose c hc using con
  let C := ∑ h ∈ Finset.univ.erase (0:H), c h
  have eval (P : E.toAffine.Point) (bad : r P ∉ H.map r) :
      ∃ h, s (φ P) = .some
        ((∑ t : H, affineCoords D.toAffine (r P + r t.val) false) - π C)
        (∑ t : H, affineCoords D.toAffine (r P + r t.val) true) h := by
    have hp : P ∉ H := fun h => bad ⟨P,h,rfl⟩
    have hn : φ P ≠ 0 := fun h => hp (by rw [← hk]; exact h)
    have nz (h : H) : r (P+h.val) ≠ 0 := by
      rw [map_add]
      intro h0
      exact bad ⟨-h.val,H.neg_mem h.property,(map_neg r _).trans
        (eq_neg_of_add_eq_zero_left h0).symm⟩
    choose x y hx hy hxr hyr using fun h : H => jetSection_coords i π E D r hr _ (nz h)
    have ex : i ((∑ t : H, x t) - C) = affineCoords W.toAffine (φ P) false := by
      unfold C
      rw [map_sub,map_sum,map_sum,(coords P hp).1]
      exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun h _ => hx h)
        (Finset.sum_congr rfl fun h hh => (hc h (Finset.mem_erase.mp hh).1).1)
    have ey : i (∑ t : H, y t) = affineCoords W.toAffine (φ P) true := by
      rw [map_sum,(coords P hp).2]
      exact Finset.sum_congr rfl fun h _ => hy h
    simpa only [map_sub,map_sum,hxr,hyr,map_add] using readPoint _ hn _ _ ex ey
  have hC : π C = ∑ h ∈ Finset.univ.erase (0:H), affineCoords D.toAffine (r h.val) false := by
    unfold C
    rw [map_sum]
    exact Finset.sum_congr rfl fun h hh => (hc h (Finset.mem_erase.mp hh).1).2
  obtain ⟨P,rfl⟩ := sur y
  obtain ⟨_,eq⟩ := eval P hy
  rw [comm,eq,← hC]
  exact ⟨rfl,rfl⟩

#print axioms firstPeriodSpecialCoords
end Q484.MixedSlots
