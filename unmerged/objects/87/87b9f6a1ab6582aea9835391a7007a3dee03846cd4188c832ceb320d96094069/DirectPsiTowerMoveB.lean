import Q484.HeightFull.RankArchVectorAdd
import Q484.SignedFull.DirectPsiOrbitDenPure
namespace Q484.Signed.Direct
open Q484.Height Q484.HeightDisk Q484.HeightFull PowerSeries
open scoped Classical
set_option maxHeartbeats 2100000
variable {K G : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [AddCommGroup G] {p : ℕ} (E : WeierstrassCurve K) [E.IsElliptic]
    (W Z : PowerSeries K) (D : AddSubgroup E.toAffine.Point) (e : parameterDisk p K ≃+ D)
    (π : G →+ E.toAffine.Point) (b : G → K)
    (law : ∀ a d, π a ≠ 0 → π d ≠ 0 → π a + π d ≠ 0 →
      b (a+d) = b a + b d - (longAffineSlope E (π a) (π d) + E.a₁/2))
    (hz : ∀ u v : parameterDisk p K, longL E W Z (u+v).val =
      longL E W Z u.val + longL E W Z v.val + longDiskSlope E (e u).val (e v).val)

include law hz in
theorem moveBMult (A : G) (r : parameterDisk p K) (hr : π A = (e r).val)
    (nr : r.val ≠ 0) (m : ℕ) (hm : m ≠ 0) :
    b (m • A) + longL E W Z (m • r).val = (m:K) * (b A + longL E W Z r.val) := by
  have nz (n : ℕ) (hn : n ≠ 0) : π (n • A) ≠ 0 := by
    rw [map_nsmul,hr,← AddSubgroup.coe_nsmul,← map_nsmul]
    intro h
    have eq : n • r = 0 := e.injective (by rw [map_zero]; exact Subtype.ext h)
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn) nr (by
      rw [← nsmul_eq_mul]; exact congrArg Subtype.val eq)
  have na : π A ≠ 0 := by simpa using nz 1 one_ne_zero
  induction m with
  | zero => exact (hm rfl).elim
  | succ m ih =>
    by_cases h : m = 0
    · subst m; simp
    have ns : π (m • A) + π A ≠ 0 := by rw [← map_add,← succ_nsmul]; exact nz _ hm
    have ml := law (m • A) A (nz m h) na ns
    have z := hz (m • r) r
    have he : (e (m • r)).val = π (m • A) := by rw [map_nsmul,AddSubgroup.coe_nsmul,map_nsmul,hr]
    rw [he,← hr,longDiskSlope,
      if_neg (by simp only [nz m h,na,ns,or_self,not_false_eq_true])] at z
    rw [succ_nsmul,succ_nsmul,Nat.cast_succ]
    linear_combination ml + z + ih h

include law hz in
theorem moveBPositive {N : ℕ} [NeZero N] (T Y R : G) (m : ℕ) (hm : m ≠ 0)
    (kill : N • T = 0) (div : N • Y = m • R)
    (q r : parameterDisk p K) (hq : π Y = π T + (e q).val) (hr : π R = (e r).val)
    (nr : r.val ≠ 0) (nt : π T ≠ 0) (ny : π Y ≠ 0) :
    b Y = b T + ((m:K)/N)*(b R + longL E W Z r.val) - longL E W Z q.val -
      longDiskSlope E (π T) (e q).val := by
  have h : π (Y-T) = (e q).val := by rw [map_sub,hq,add_sub_cancel_left]
  have div' : N • (Y-T) = m • R := by rw [smul_sub,div,kill,sub_zero]
  have eq : N • q = m • r := by
    apply e.injective
    apply Subtype.ext
    rw [map_nsmul,map_nsmul,AddSubgroup.coe_nsmul,AddSubgroup.coe_nsmul,← h,← hr,
      ← map_nsmul,← map_nsmul,div']
  have nq : q.val ≠ 0 := by
    intro hh
    have f : (N:K)*q.val = (m:K)*r.val := by
      rw [← nsmul_eq_mul,← nsmul_eq_mul]; exact congrArg Subtype.val eq
    rw [hh,mul_zero] at f
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hm) nr f.symm
  have np : π (Y-T) ≠ 0 := by
    rw [h]
    intro hh
    exact nq (congrArg Subtype.val (show q = 0 from e.injective (by rw [map_zero]; exact Subtype.ext hh)))
  have ns : π T + π (Y-T) ≠ 0 := by rw [h,← hq]; exact ny
  have add := law T (Y-T) nt np ns
  rw [add_sub_cancel] at add
  have v := moveBMult E W Z D e π b law hz (Y-T) q h nq N (NeZero.ne N)
  rw [div',eq,moveBMult E W Z D e π b law hz R r hr nr m hm] at v
  rw [← h,longDiskSlope,if_neg (by simp only [nt,np,ns,or_self,not_false_eq_true])]
  have hn : (N:K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [div_mul_eq_mul_div,← v,mul_div_cancel_left₀ _ hn]
  linear_combination add
#print axioms moveBPositive
end Q484.Signed.Direct




