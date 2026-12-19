import Q484.CrystalFull.Deuring72Torsion

namespace Q484.Crystal
universe u

variable {K : Type u} [Field K] [DecidableEq K] [IsSepClosed K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (count : TraceTorsionCount.{u} p)
    (E : WeierstrassCurve K) [E.IsElliptic]

include count in
theorem deuring72_sep_infinite :
    Set.Infinite {x : E.toAffine.Point | ∃ n : ℕ, 0 < n ∧ ¬ p ∣ n ∧ n • x = 0} := by
  intro h
  let S : Set E.toAffine.Point := {x | ∃ n : ℕ, 0 < n ∧ ¬ p ∣ n ∧ n • x = 0}
  haveI : Finite S := h.to_subtype
  let n := p * Nat.card S + 1
  have prime : p.Prime := Fact.out
  have hn : 0 < n := Nat.succ_pos _
  have hp : ¬ p ∣ n := by
    intro hd
    have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_right p (Nat.card S))).mp hd
    exact prime.not_dvd_one h1
  let f : {x : E.toAffine.Point // n • x = 0} → S :=
    fun x => ⟨x.val,n,hn,hp,x.property⟩
  have inj : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun x : S => x.val) he)
  have bound := Nat.card_le_card_of_injective f inj
  rw [count K E n hn hp] at bound
  have hle : Nat.card S ≤ p * Nat.card S := by
    simpa only [one_mul] using Nat.mul_le_mul_right (Nat.card S) prime.one_lt.le
  have hlt : Nat.card S < n := Nat.lt_succ_of_le hle
  nlinarith

include count in
theorem deuring72_sep_end (L : Type u) [Field L] [DecidableEq L] [Algebra K L]
    [IsAlgClosed L] [CharP L p] (b : AddMonoid.End (E.map (algebraMap K L)).toAffine.Point)
    (x : E.toAffine.Point) (hx : ∃ n : ℕ, 0 < n ∧ ¬ p ∣ n ∧ n • x = 0) :
    ∃ y : E.toAffine.Point, traceKernelPoint E L y = b (traceKernelPoint E L x) := by
  obtain ⟨n,hn,hp,hx⟩ := hx
  have hb : n • b (traceKernelPoint E L x) = 0 := by
    rw [← map_nsmul, ← traceKernelPointHom_apply, ← map_nsmul, hx, map_zero, map_zero]
  obtain ⟨y,_,hy⟩ := deuring72_torsion_card E n hn (count K E n hn hp)
    (count L (E.map (algebraMap K L)) n hn hp) _ hb
  exact ⟨y,hy⟩

end Q484.Crystal
