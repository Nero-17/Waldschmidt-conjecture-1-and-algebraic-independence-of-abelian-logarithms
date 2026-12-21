import Q484.Crystal.RealVeluPairEquiv23

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots
set_option maxHeartbeats 4000000

theorem firstDeuringRealVeluPairLift23 {G D C : Type}
    [AddCommGroup G] [AddCommGroup D] [AddCommGroup C]
    (r : G →+ D) (src : D ≃+ C) (J w : C →+ C)
    (jj : ∀ x, J (J x) = -x)
    (good : ∃ e : killedBy 4900 G ≃+ killedBy 4900 D, ∀ x, (e x).val = r x.val)
    (H : Fin 4 → AddSubgroup G)
    (hH : ∀ j x, x ∈ H j ↔ (4900 : ℕ) • x = 0 ∧
      firstPeriodPointMaps J w j (src (r x)) = 0) :
    ∃ (e : killedBy 25 G ≃+ killedBy 25 D) (f : (H 0 × H 2) ≃+ killedBy 25 D),
      (∀ x, (e x).val = r x.val) ∧
      (∀ p, (f p).val = r p.1.val + r p.2.val) ∧
      ∀ p, (e.symm (f p)).val = p.1.val + p.2.val := by
  obtain ⟨pair,hpair⟩ := firstDeuringRealVeluPairEquiv23 r src J w jj good H hH
  obtain ⟨u,hu⟩ := good
  have large {V : Type} [AddCommGroup V] (x : killedBy 25 V) :
      (4900 : ℕ) • x.val = 0 := by
    rw [show (4900 : ℕ) = 196 * 25 by decide,mul_smul,
      show (25 : ℕ) • x.val = 0 from x.property,smul_zero]
  let t : killedBy 25 G →+ killedBy 25 D :=
    { toFun := fun x => ⟨r x.val,by
        change (25 : ℕ) • r x.val = 0
        rw [← map_nsmul,show (25 : ℕ) • x.val = 0 from x.property,map_zero]⟩
      map_zero' := Subtype.ext (map_zero r)
      map_add' := fun x y => Subtype.ext (map_add r x.val y.val) }
  have inj : Function.Injective t := by
    intro x y h
    let X : killedBy 4900 G := ⟨x.val,large x⟩
    let Y : killedBy 4900 G := ⟨y.val,large y⟩
    have hxy : u X = u Y := by
      apply Subtype.ext
      rw [hu X,hu Y]
      exact congrArg Subtype.val h
    have hXY : X = Y := u.injective hxy
    have hv : X.val = Y.val := congrArg (fun z : killedBy 4900 G => z.val) hXY; simpa [X, Y] using hv
  have onto : Function.Surjective t := by
    intro y
    let Y : killedBy 4900 D := ⟨y.val,large y⟩
    have hy : (25 : ℕ) • Y = 0 := Subtype.ext (show (25 : ℕ) • y.val = 0 from y.property)
    have hx : (25 : ℕ) • u.symm Y = 0 := by rw [← map_nsmul,hy,map_zero]
    refine ⟨⟨(u.symm Y).val,congrArg Subtype.val hx⟩,?_⟩
    apply Subtype.ext
    change r (u.symm Y).val = y.val
    exact (hu (u.symm Y)).symm.trans (congrArg Subtype.val (u.apply_symm_apply Y))
  let e := AddEquiv.ofBijective t ⟨inj,onto⟩
  have he (x : killedBy 25 G) : (e x).val = r x.val := rfl
  refine ⟨e,pair.trans e,he,?_,?_⟩
  · intro p
    change (e (pair p)).val = _
    rw [he,hpair,map_add]
  · intro p
    change (e.symm (e (pair p))).val = _
    rw [e.symm_apply_apply,hpair]

#print axioms firstDeuringRealVeluPairLift23
end Q484.Crystal.NeroFirstCopy
