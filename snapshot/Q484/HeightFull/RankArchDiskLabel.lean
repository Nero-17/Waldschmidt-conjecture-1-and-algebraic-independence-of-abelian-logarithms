import Q484.HeightFull.RankArchDiskDivision

namespace Q484.Height
open Q484.HeightDisk Q484.Crystal
variable {G B C : Type} [AddCommGroup G] [AddCommGroup B] [AddCommGroup C]
    {K : Type} [NormedField K] [IsUltrametricDist K] {p N : ℕ}
    {H : AddSubgroup C} {π : G →+ B} {g : G}

theorem rankArchDiskTorsionOnto [NeZero N]
    (P : B →+ C) (inj : Function.Injective P)
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    (size : Nat.card {a : C // N • a = 0} = N^2) :
    Function.Surjective (torsionProjection N P) := by
  have card : Nat.card (killedBy N B) = N^2 := by
    rw [Nat.card_congr β.toEquiv,Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card,pow_two]
  letI : Finite (killedBy N C) :=
    Nat.finite_of_card_ne_zero (size.trans_ne (pow_ne_zero 2 (NeZero.ne N)))
  have hi : Function.Injective (torsionProjection N P) :=
    fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h))
  exact ((Nat.bijective_iff_injective_and_card (torsionProjection N P)).mpr
    ⟨hi,card.trans size.symm⟩).2

theorem rankArchDiskLabel [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [NeZero N]
    (P : B →+ C) (inj : Function.Injective P) (e : parameterDisk p K ≃+ H)
    (cop : ¬ p ∣ N) (β : killedBy N B ≃+ ZMod N × ZMod N)
    (size : Nat.card {a : C // N • a = 0} = N^2)
    (mem : g ∈ rankArchDiskSubgroup π (H.comap P) N)
    (out : π g ∉ H.comap P) :
    ∃ b : killedBy N B, ∃ u : parameterDisk p K,
      b.val ≠ 0 ∧ P (π g) = P b.val + (e u).val ∧ π g - b.val ∈ H.comap P := by
  obtain ⟨a,u,ha,hu,nz⟩ := rankArchDiskPreimage_split P e cop mem
  obtain ⟨b,hb⟩ := rankArchDiskTorsionOnto P inj β size ⟨a,ha⟩
  have pb : P b.val = a := congrArg Subtype.val hb
  refine ⟨b,u,?_,by rw [pb,hu],?_⟩
  · intro h
    exact nz out (by rw [← pb,h,map_zero])
  · change P (π g - b.val) ∈ H
    rw [map_sub,hu,pb,add_sub_cancel_left]
    exact (e u).property

#print axioms rankArchDiskTorsionOnto
#print axioms rankArchDiskLabel
end Q484.Height

