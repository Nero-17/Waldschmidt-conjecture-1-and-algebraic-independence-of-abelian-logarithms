import Q484.HeightFull.LongDivisionExplicit
import Q484.HeightFull.RankArchTorusRow
namespace Q484.HeightGrid
open Q484.HeightDisk Q484.Height
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    {B G I : Type} [AddCommGroup B] [AddCommGroup G]
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (H : AddSubgroup B) (e : parameterDisk p K ≃+ H)
    {N : ℕ} [NeZero N]

include e in
theorem rankArchTorusRow_free (b : B) (hb : b ∈ H) (h : N • b = 0) : b = 0 := by
  let z : H := ⟨b,hb⟩
  have hz : N • z = 0 := Subtype.ext h
  have he : N • e.symm z = 0 := by rw [← map_nsmul,hz,map_zero]
  have hk : N • (e.symm z).val = (0:K) := congrArg Subtype.val he
  rw [nsmul_eq_mul] at hk
  have hv : e.symm z = 0 :=
    Subtype.ext ((mul_eq_zero.mp hk).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne N)))
  have hzero : z = 0 := e.symm.injective (hv.trans (map_zero _).symm)
  exact congrArg Subtype.val hzero

theorem rankArchTorusRow_diskDiv (cop : ¬ p ∣ N) (r : parameterDisk p K) (m : ℕ) :
    N • (e (longDivisionParam p N cop r m)).val = m • (e r).val := by
  have hn : (N:K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hq : N • longDivisionParam p N cop r m = m • r := by
    apply Subtype.ext
    change N • ((m:K)*r.val/(N:K)) = m • r.val
    rw [nsmul_eq_mul,nsmul_eq_mul,mul_div_cancel₀ _ hn]
  change (N • e (longDivisionParam p N cop r m)).val = _
  rw [← map_nsmul,hq,map_nsmul]
  rfl

include e in
theorem rankArchTorusRow_disk [LinearOrder I] (cop : ¬ p ∣ N)
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    (π : I → G →+ B) (R Q : G) (n : ℕ) (hQ : N • Q = n • R)
    (small : ∀ i, π i R ∈ H) :
    Function.Injective (fun z : killedBy N B => QuotientAddGroup.mk' H z.val) ∧
    (∀ i, rankArchTorusRow (π i) H R = 0) ∧
    ∃ r : I → ZMod N × ZMod N, ∀ i, rankArchTorusRow (π i) H Q =
      QuotientAddGroup.mk' H (β.symm (r i)).val := by
  refine ⟨rankArchTorusRow_inj H (rankArchTorusRow_free p H e),
    fun i => (rankArchTorusRow_zero (π i) H R).mpr (small i),
    rankArchTorusRow_division β π H (n • R) Q hQ ?_⟩
  intro i
  let r := e.symm ⟨π i R,small i⟩
  refine ⟨_,(e (longDivisionParam p N cop r n)).property,?_⟩
  rw [rankArchTorusRow_diskDiv,map_nsmul]
  simp [r]

#print axioms rankArchTorusRow_disk
end
end Q484.HeightGrid
