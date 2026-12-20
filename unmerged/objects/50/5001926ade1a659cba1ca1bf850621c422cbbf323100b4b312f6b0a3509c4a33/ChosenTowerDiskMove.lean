import Q484.HeightFull.RankArchTorusRowDisk
import Q484.HeightFull.ChosenTowerLocalMove
open scoped Classical
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.HeightDisk Q484.Height Q484.Crystal
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    {B G : Type} [AddCommGroup B] [AddCommGroup G]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {N : ℕ} [NeZero N]
set_option maxHeartbeats 1200000
theorem chosenTowerDiskMove (E : WeierstrassCurve K) [E.IsElliptic] (W Z : PowerSeries K)
    (D : AddSubgroup E.toAffine.Point) (param : parameterDisk p K ≃+ D)
    (hp : ∀ q : parameterDisk p K, (param q).val = longGroupPoint E W Z q.val)
    (P : B →+ E.toAffine.Point) (π : G →+ B) (R a : G) (T : B) (n t : ℕ)
    (hT : N • T = 0) (ha : N • a = t • (n • R))
    (hs : rankArchTorusRow π (D.comap P) a = QuotientAddGroup.mk' (D.comap P) T)
    (z u : K) (hz : ‖z‖ ≤ ((p:ℝ)^6)⁻¹) (hu : ‖u‖ ≤ ((p:ℝ)^6)⁻¹)
    (hR : P (π R) = longGroupPoint E W Z z)
    (he : u = (n:K)*((t:K)/(N:K))*z) :
    P (π a) = P T + longGroupPoint E W Z u := by
  let r : parameterDisk p K := ⟨z,hz⟩
  let v : parameterDisk p K := ⟨u,hu⟩
  have h : N • v = t • (n • r) := by
    apply Subtype.ext
    change N • u = t • (n • z)
    rw [he,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul]
    have hn : (N:K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    field_simp <;> ring
  have hm : P (π a) - P T ∈ D := by
    rw [← map_sub]
    change π a - T ∈ D.comap P
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' (D.comap P) (π a - T) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hs
  have hv : N • (param v).val = t • (n • P (π R)) := by
    rw [hR,← show (param r).val = longGroupPoint E W Z z from hp r]
    change (N • param v).val = _
    rw [← map_nsmul,h,map_nsmul,map_nsmul]
    rfl
  have heq : P (π a) - P T - (param v).val = 0 := by
    apply rankArchTorusRow_free (N:=N) p D param _ (D.sub_mem hm (param v).property)
    rw [smul_sub,smul_sub,hv,← map_nsmul,← map_nsmul,ha,← map_nsmul,hT,map_zero,
      sub_zero,map_nsmul,map_nsmul,map_nsmul,map_nsmul,sub_self]
  rw [← show (param v).val = longGroupPoint E W Z u from hp v,add_comm]
  exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp heq)
#print axioms chosenTowerDiskMove
end Q484.Signed.Direct
