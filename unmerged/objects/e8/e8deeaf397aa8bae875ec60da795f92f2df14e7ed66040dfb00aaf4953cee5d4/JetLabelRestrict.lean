import Q484.CrystalFull.JetLabelLift

namespace Q484.CrystalFull
open Q484.Height
noncomputable section

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] {L N : ℕ}

def JetLabelAdd (L : ℕ) (r : G → H) : Prop :=
  ∀ P Q, L • P = 0 → L • Q = 0 → r (P+Q) = r P + r Q

theorem jetLabelMultiple (dvd : N ∣ L) {P : G} (h : N • P = 0) : L • P = 0 := by
  obtain ⟨m,rfl⟩ := dvd
  rw [Nat.mul_comm,mul_smul,h,smul_zero]

variable {r : G → H}

def JetLabelAdd.hom (add : JetLabelAdd L r) (dvd : N ∣ L) : killedBy N G →+ H where
  toFun x := r x.val
  map_zero' := by
    have h : r 0 = r 0 + r 0 := by simpa only [zero_add] using
      add 0 0 (smul_zero _) (smul_zero _)
    exact add_left_cancel (show r 0 + r 0 = r 0 + 0 by rw [← h,add_zero])
  map_add' x y := add x.val y.val (jetLabelMultiple dvd x.property)
    (jetLabelMultiple dvd y.property)

def JetLabelAdd.torsion (add : JetLabelAdd L r) (dvd : N ∣ L) :
    killedBy N G →+ killedBy N H where
  toFun x := ⟨add.hom dvd x, by
    change N • add.hom dvd x = 0
    have h : N • x = 0 := Subtype.ext x.property
    rw [← map_nsmul,h,map_zero]⟩
  map_zero' := Subtype.ext (map_zero (add.hom dvd))
  map_add' x y := Subtype.ext (map_add (add.hom dvd) x y)

theorem JetLabelAdd.orbit (add : JetLabelAdd L r) {Q T : G}
    (hq : L • Q = 0) (ht : L • T = 0) (hz : r T = 0) (j : ℕ) :
    r (Q+j • T) = r Q := by
  let f := add.hom (dvd_refl L)
  change f (⟨Q,hq⟩ + j • (⟨T,ht⟩ : killedBy L G)) = f ⟨Q,hq⟩
  rw [map_add,map_nsmul,show f ⟨T,ht⟩ = 0 from hz,smul_zero,add_zero]

theorem jetLabelPoint_of_spec (e : killedBy N G ≃+ killedBy N H) (he : ∀ P, (e P).val = r P.val)
    (T : H) (h : N • T = 0) :
    N • jetLabelPoint e T = 0 ∧ r (jetLabelPoint e T) = T := by
  rw [jetLabelPoint_val e T h]
  exact ⟨(e.symm ⟨T,h⟩).property,(he _).symm.trans
    (congrArg Subtype.val (e.apply_symm_apply ⟨T,h⟩))⟩

theorem jetLabelInj_of_spec (e : killedBy N G ≃+ killedBy N H)
    (he : ∀ P, (e P).val = r P.val) (P Q : G) (hp : N • P = 0) (hq : N • Q = 0)
    (h : r P = r Q) : P = Q := by
  exact congrArg Subtype.val (e.injective (show e ⟨P,hp⟩ = e ⟨Q,hq⟩ from
    Subtype.ext ((he ⟨P,hp⟩).trans (h.trans (he ⟨Q,hq⟩).symm))))

end
end Q484.CrystalFull
