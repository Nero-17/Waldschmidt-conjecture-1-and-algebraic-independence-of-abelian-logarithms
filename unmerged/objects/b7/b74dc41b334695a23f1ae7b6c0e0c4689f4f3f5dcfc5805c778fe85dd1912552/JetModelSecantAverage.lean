import Q484.CrystalFull.JetModelSecantCross
import Q484.Crystal.InfPoints
namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve.Affine
set_option maxHeartbeats 1500000
variable {K H : Type} [Field K] [DecidableEq K] [CharZero K] [IsAlgClosed K]
  [AddCommGroup H] [Finite H] (W : WeierstrassCurve.Affine K) [W.IsElliptic]

theorem jetSec_average (f : H →+ W.Point) :
    ∃ b : H → K, ∀ T U : H, f T ≠ 0 → f U ≠ 0 →
      affineCoords W (f T) false ≠ affineCoords W (f U) false →
      b T + b U - b (T+U) = jetSec W (f T) (f U) := by
  classical
  letI := Fintype.ofFinite H
  letI : Infinite W.Point := infinite_affine_points W
  obtain ⟨R,hR⟩ := (Set.finite_range f).exists_notMem
  let P (i : H) := R + f i
  have out (i t : H) : P i ≠ f t := by
    intro e
    apply hR
    exact ⟨t-i,by rw [map_sub,← e]; unfold P; abel⟩
  have np (i : H) : P i ≠ 0 := by simpa using out i 0
  have sep (i t : H) (nt : f t ≠ 0) : affineCoords W (P i) false ≠ affineCoords W (f t) false :=
    (trace_slope_coordinate W _ _ nt (np i) (out i t) (by simpa using out i (-t))).symm
  refine ⟨fun t => (∑ i, jetSec W (P i) (f t)) / (Fintype.card H:K),?_⟩
  intro T U nt nu ht
  have ntu : f (T+U) ≠ 0 := by
    rw [map_add,ne_eq,← neg_eq_iff_add_eq_zero]
    exact fun e => ht ((trace_slope_coordinate_iff W _ _ nt nu).mpr (.inr e.symm))
  have eq (i : H) :
      jetSec W (P i) (f T) + jetSec W (P (i+T)) (f U) =
      jetSec W (f T) (f U) + jetSec W (P i) (f (T+U)) := by
    have ep : P (i+T) = P i + f T := by simp [P,add_assoc]
    rw [ep,map_add]
    exact jetSec_cocycle W _ _ _ (np i) nt nu (sep i T nt) ht.symm
      (by rw [← ep]; exact (sep _ U nu).symm) (by rw [← map_add]; exact sep _ _ ntu)
  have total := Finset.sum_congr (show (Finset.univ : Finset H) = Finset.univ from rfl) (fun i _ => eq i)
  have shift := Equiv.sum_comp (Equiv.addRight T) (fun i => jetSec W (P i) (f U))
  simp only [Equiv.coe_addRight] at shift
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,shift,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at total
  rw [← add_div,← sub_div,div_eq_iff (by exact_mod_cast Fintype.card_ne_zero)]
  linear_combination total
end Q484.CrystalFull
