import Q484.CrystalFull.Deuring72Torsion

namespace Q484.Crystal
universe u

theorem deuring72_infinite_torsion {K : Type u} [Field K] [DecidableEq K]
    [IsAlgClosed K] [CharZero K] (count : TraceTorsionCount.{u} 0)
    (E : WeierstrassCurve K) [E.IsElliptic] :
    Set.Infinite {P : E.toAffine.Point | ∃ n : ℕ, 0 < n ∧ n • P = 0} := by
  intro h
  let S : Set E.toAffine.Point := {P | ∃ n : ℕ, 0 < n ∧ n • P = 0}
  haveI : Finite S := h.to_subtype
  let n := Nat.card S + 1
  have hn : 0 < n := Nat.succ_pos _
  let f : {P : E.toAffine.Point // n • P = 0} → S :=
    fun P => ⟨P.val,n,hn,P.property⟩
  have inj : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun x : S => x.val) he)
  have bound := Nat.card_le_card_of_injective f inj
  rw [count K E n hn (by simpa only [zero_dvd_iff] using hn.ne')] at bound
  unfold n at bound
  nlinarith

end Q484.Crystal
