import Q484.MixedSlots.FirstPeriodPointOrder
import Q484.Height.VectorTorsion

namespace Q484.MixedSlots
open Q484.Height Q484.Crystal.NeroFirstCopy

variable {E D : Type} [AddCommGroup E] [AddCommGroup D]

theorem firstPeriodPointCard (e : killedBy 4900 E ≃+ killedBy 4900 D)
    (n : ℕ) (dvd : n ∣ 4900) (count : Nat.card (killedBy n E) = n ^ 2) :
    Nat.card {x : D // n • x = 0} = n ^ 2 := by
  have lift {G : Type} [AddCommGroup G] (x : killedBy n G) : 4900 • x.val = 0 := by
    obtain ⟨k,hk⟩ := dvd
    rw [hk,mul_comm,mul_smul,show n • x.val = 0 from x.property,smul_zero]
  have transfer {G H : Type} [AddCommGroup G] [AddCommGroup H]
      (u : killedBy 4900 G ≃+ killedBy 4900 H) (x : killedBy n G) :
      n • (u ⟨x.val,lift x⟩).val = 0 := by
    have hx : n • (⟨x.val,lift x⟩ : killedBy 4900 G) = 0 := Subtype.ext x.property
    have hu := congrArg u hx
    rw [map_nsmul,map_zero] at hu
    exact congrArg (fun y : killedBy 4900 H => y.val) hu
  let f : killedBy n E ≃ killedBy n D :=
    { toFun := fun x => ⟨(e ⟨x.val,lift x⟩).val,transfer e x⟩
      invFun := fun y => ⟨(e.symm ⟨y.val,lift y⟩).val,transfer e.symm y⟩
      left_inv := fun x => Subtype.ext (congrArg (fun z : killedBy 4900 E => z.val)
        (e.symm_apply_apply ⟨x.val,lift x⟩))
      right_inv := fun y => Subtype.ext (congrArg (fun z : killedBy 4900 D => z.val)
        (e.apply_symm_apply ⟨y.val,lift y⟩)) }
  exact (Nat.card_congr f).symm.trans count

theorem firstPeriodPointOrderFromSource (e : killedBy 4900 E ≃+ killedBy 4900 D)
    (J w : D →+ D) (jj : ∀ x, J (J x) = -x) (ww : ∀ x, w (w x) = (-3 : ℤ) • x)
    (anti : ∀ x, J (w x) = -w (J x))
    (sur : Function.Surjective (fun x : D => (4900 : ℕ) • x))
    (count25 : Nat.card (killedBy 25 E) = 25 ^ 2)
    (count196 : Nat.card (killedBy 196 E) = 196 ^ 2) :
    ∀ j, Nat.card (firstPeriodPointMaps J w j).ker = firstDenominator j ^ 2 := by
  have smaller (n : ℕ) (dvd : n ∣ 4900) : Function.Surjective (fun x : D => n • x) := by
    intro y
    obtain ⟨x,hx⟩ := sur y
    obtain ⟨k,hk⟩ := dvd
    exact ⟨k • x, (mul_smul n k x).symm.trans ((congrArg (fun m : ℕ => m • x) hk.symm).trans hx)⟩
  exact firstPeriodPointOrder J w jj ww anti (smaller 25 (by decide)) (smaller 196 (by decide))
    (firstPeriodPointCard e 25 (by decide) count25)
    (firstPeriodPointCard e 196 (by decide) count196)

#print axioms firstPeriodPointOrderFromSource
end Q484.MixedSlots
