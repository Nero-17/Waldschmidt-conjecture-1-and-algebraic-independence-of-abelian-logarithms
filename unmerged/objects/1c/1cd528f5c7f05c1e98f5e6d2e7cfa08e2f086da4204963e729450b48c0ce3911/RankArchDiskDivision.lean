import Q484.HeightComplex.RankArchDiskPreimage
import Q484.HeightFull.RankArchTorusJoint

namespace Q484.Height
open Q484.HeightDisk Q484.Crystal
variable {G B C I : Type} [AddCommGroup G] [AddCommGroup B] [AddCommGroup C]
    {K : Type} [NormedField K] [IsUltrametricDist K] {p N : ℕ}
    {H : AddSubgroup C}

theorem rankArchDiskDivision [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [NeZero N]
    (P : B →+ C) (inj : Function.Injective P) (e : parameterDisk p K ≃+ H)
    (cop : ¬ p ∣ N) (β : killedBy N B ≃+ ZMod N × ZMod N)
    (size : Nat.card {a : C // N • a = 0} = N^2)
    (π : I → G →+ B) (R Q : G) (n : ℕ) (hQ : N • Q = n • R)
    (small : ∀ i, π i R ∈ H.comap P) :
    ∀ i, ∃ b ∈ H.comap P, N • b = n • π i R := by
  have card : Nat.card (killedBy N B) = N^2 := by
    rw [Nat.card_congr β.toEquiv,Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card,pow_two]
  letI : Finite (killedBy N C) :=
    Nat.finite_of_card_ne_zero (size.trans_ne (pow_ne_zero 2 (NeZero.ne N)))
  have hi : Function.Injective (torsionProjection N P) :=
    fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h))
  have onto := ((Nat.bijective_iff_injective_and_card (torsionProjection N P)).mpr
    ⟨hi,card.trans size.symm⟩).2
  intro i
  have nq : N • π i Q = n • π i R := by rw [← map_nsmul,hQ,map_nsmul]
  have mem : Q ∈ rankArchDiskSubgroup (π i) (H.comap P) N := by
    rw [rankArchDisk_mem,nq]
    exact (H.comap P).nsmul_mem (small i) n
  obtain ⟨a,u,ha,hu,_⟩ := rankArchDiskPreimage_split P e cop mem
  obtain ⟨b,hb⟩ := onto ⟨a,ha⟩
  have pb : P b.val = a := congrArg Subtype.val hb
  refine ⟨π i Q - b.val,?_,?_⟩
  · change P (π i Q - b.val) ∈ H
    rw [map_sub,hu,pb,add_sub_cancel_left]
    exact (e u).property
  · have h : N • b.val = 0 := b.property
    rw [smul_sub,h,sub_zero,nq]
#print axioms rankArchDiskDivision
end Q484.Height

