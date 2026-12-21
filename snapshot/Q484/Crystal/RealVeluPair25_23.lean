import Q484.Crystal.RealVeluDefineFour23
import Q484.MixedSlots.FirstPeriodLocalOrder

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots
set_option maxHeartbeats 4000000

theorem firstDeuringRealVeluPair25_23 {G D C : Type}
    [AddCommGroup G] [AddCommGroup D] [AddCommGroup C]
    (r : G →+ D) (src : D ≃+ C) (J w : C →+ C)
    (jj : ∀ x, J (J x) = -x)
    (good : ∃ e : killedBy 4900 G ≃+ killedBy 4900 D, ∀ x, (e x).val = r x.val)
    (H : Fin 4 → AddSubgroup G)
    (hH : ∀ j x, x ∈ H j ↔ (4900 : ℕ) • x = 0 ∧
      firstPeriodPointMaps J w j (src (r x)) = 0) :
    (∀ x, x ∈ H 0 → x ∈ H 2 → x = 0) ∧
    ∀ x : G, (25 : ℕ) • x = 0 → ∃ y ∈ H 0, ∃ z ∈ H 2, y + z = x := by
  let A := firstPeriodPointMaps J w 0
  let B := firstPeriodPointMaps J w 2
  have a (x : C) : A x = (-4 : ℤ) • x + (3 : ℤ) • J x := rfl
  have b (x : C) : B x = (-4 : ℤ) • x - (3 : ℤ) • J x := rfl
  have ab (x : C) : A (B x) = (25 : ℕ) • x := by
    rw [a, b, map_sub, map_zsmul, map_zsmul, jj]
    abel
  have ba (x : C) : B (A x) = (25 : ℕ) • x := by
    rw [b, a, map_add, map_zsmul, map_zsmul, jj]
    abel
  have split (x : C) : (3 : ℕ) • B x + (3 : ℕ) • A x + (25 : ℕ) • x = x := by
    rw [a,b]
    abel
  obtain ⟨e,he⟩ := good
  let t := src.toAddMonoidHom.comp r
  have kill (x : G) (hx : (4900 : ℕ) • x = 0) (ht : t x = 0) : x = 0 := by
    have hr : r x = 0 := src.injective (ht.trans (map_zero src).symm)
    let u : killedBy 4900 G := ⟨x,hx⟩
    have hu : e u = 0 := Subtype.ext ((he u).trans hr)
    exact congrArg Subtype.val (e.injective (hu.trans (map_zero e).symm))
  constructor
  · intro x hx hy
    obtain ⟨h,hA⟩ := (hH 0 x).mp hx
    have ha : A (t x) = 0 := hA
    have hb : B (t x) = 0 := ((hH 2 x).mp hy).2
    apply kill x h
    have hs := split (t x)
    rw [← ab,hb,ha,map_zero,smul_zero,zero_add,add_zero] at hs
    exact hs.symm
  intro x hx
  have hx' : (4900 : ℕ) • x = 0 := by
    rw [show (4900 : ℕ) = 196 * 25 by decide,mul_smul,hx,smul_zero]
  have ht : (25 : ℕ) • t x = 0 := by rw [← map_nsmul,hx,map_zero]
  have lift (v : C) (hv : (4900 : ℕ) • v = 0) :
      ∃ y : G, (4900 : ℕ) • y = 0 ∧ t y = v := by
    let u : killedBy 4900 D := ⟨src.symm v,by
      change (4900 : ℕ) • src.symm v = 0
      rw [← map_nsmul,hv,map_zero]⟩
    refine ⟨(e.symm u).val,(e.symm u).property,?_⟩
    change src (r (e.symm u).val) = v
    rw [← he,e.apply_symm_apply]
    exact src.apply_symm_apply v
  obtain ⟨y,hy,ty⟩ := lift ((3 : ℕ) • B (t x)) (by
    have htx : (4900 : ℕ) • t x = 0 := by rw [← map_nsmul,hx',map_zero]
    have hbx : (4900 : ℕ) • B (t x) = 0 := by rw [← map_nsmul,htx,map_zero]
    rw [smul_comm (4900 : ℕ) (3 : ℕ),hbx,smul_zero])
  refine ⟨y,(hH 0 y).mpr ⟨hy,?_⟩,x-y,(hH 2 (x-y)).mpr ⟨?_,?_⟩,by abel⟩
  · change A (t y) = 0
    rw [ty,map_nsmul,ab,ht,smul_zero]
  · rw [smul_sub,hx',hy,sub_zero]
  · have hs := split (t x)
    rw [ht,add_zero,← ty] at hs
    have hz : t (x-y) = (3 : ℕ) • A (t x) := by
      rw [map_sub,sub_eq_iff_eq_add,add_comm]
      exact hs.symm
    change B (t (x-y)) = 0
    rw [hz,map_nsmul,ba,ht,smul_zero]

#print axioms firstDeuringRealVeluPair25_23
end Q484.Crystal.NeroFirstCopy
