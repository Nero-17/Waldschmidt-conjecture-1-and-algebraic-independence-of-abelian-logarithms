import Q484.Crystal.RealVeluPair25_23

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots
set_option maxHeartbeats 4000000

theorem firstDeuringRealVeluPairEquiv23 {G D C : Type}
    [AddCommGroup G] [AddCommGroup D] [AddCommGroup C]
    (r : G →+ D) (src : D ≃+ C) (J w : C →+ C)
    (jj : ∀ x, J (J x) = -x)
    (good : ∃ e : killedBy 4900 G ≃+ killedBy 4900 D, ∀ x, (e x).val = r x.val)
    (H : Fin 4 → AddSubgroup G)
    (hH : ∀ j x, x ∈ H j ↔ (4900 : ℕ) • x = 0 ∧
      firstPeriodPointMaps J w j (src (r x)) = 0) :
    ∃ e : (H 0 × H 2) ≃+ killedBy 25 G, ∀ p, (e p).val = p.1.val + p.2.val := by
  obtain ⟨disj,cover⟩ := firstDeuringRealVeluPair25_23 r src J w jj good H hH
  let A := firstPeriodPointMaps J w 0
  let B := firstPeriodPointMaps J w 2
  have a (x : C) : A x = (-4 : ℤ) • x + (3 : ℤ) • J x := rfl
  have b (x : C) : B x = (-4 : ℤ) • x - (3 : ℤ) • J x := rfl
  have ab (x : C) : A (B x) = (25 : ℕ) • x := by
    rw [a,b,map_sub,map_zsmul,map_zsmul,jj]
    abel
  have ba (x : C) : B (A x) = (25 : ℕ) • x := by
    rw [b,a,map_add,map_zsmul,map_zsmul,jj]
    abel
  have kill (x : G) (hx : (4900 : ℕ) • x = 0)
      (ht : (25 : ℕ) • src (r x) = 0) : (25 : ℕ) • x = 0 := by
    obtain ⟨e,he⟩ := good
    let u : killedBy 4900 G := ⟨x,hx⟩
    have hz : e ((25 : ℕ) • u) = 0 := by
      rw [map_nsmul]
      apply Subtype.ext
      change (25 : ℕ) • (e u).val = 0
      rw [he]
      apply src.injective
      rw [map_nsmul,map_zero]
      exact ht
    exact congrArg Subtype.val (e.injective (hz.trans (map_zero e).symm))
  have left (x : H 0) : (25 : ℕ) • x.val = 0 := by
    obtain ⟨hx,ha⟩ := (hH 0 x.val).mp x.property
    apply kill _ hx
    rw [← ba,show A (src (r x.val)) = 0 from ha,map_zero]
  have right (x : H 2) : (25 : ℕ) • x.val = 0 := by
    obtain ⟨hx,hb⟩ := (hH 2 x.val).mp x.property
    apply kill _ hx
    rw [← ab,show B (src (r x.val)) = 0 from hb,map_zero]
  let f : (H 0 × H 2) →+ killedBy 25 G :=
    { toFun := fun p => ⟨p.1.val + p.2.val,by
        change (25 : ℕ) • (p.1.val + p.2.val) = 0
        rw [smul_add,left,right,zero_add]⟩
      map_zero' := Subtype.ext (zero_add (0 : G))
      map_add' := fun p q => Subtype.ext (add_add_add_comm p.1.val q.1.val p.2.val q.2.val) }
  have inj : Function.Injective f := by
    intro p q h
    have hs : p.1.val + p.2.val = q.1.val + q.2.val := congrArg Subtype.val h
    have hd : p.1.val - q.1.val = q.2.val - p.2.val := by
      calc
        _ = (p.1.val + p.2.val) - q.1.val - p.2.val := by abel
        _ = _ := by rw [hs]; abel
    have hz := disj (p.1.val - q.1.val) ((H 0).sub_mem p.1.property q.1.property)
      (hd.symm ▸ (H 2).sub_mem q.2.property p.2.property)
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp hz))
      (Subtype.ext (sub_eq_zero.mp (hd.symm.trans hz)).symm)
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨y,hy,z,hz,h⟩ := cover x.val x.property
    exact ⟨(⟨y,hy⟩,⟨z,hz⟩),Subtype.ext h⟩
  exact ⟨AddEquiv.ofBijective f ⟨inj,onto⟩,fun _ => rfl⟩

#print axioms firstDeuringRealVeluPairEquiv23
end Q484.Crystal.NeroFirstCopy
