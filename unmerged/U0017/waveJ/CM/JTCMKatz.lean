import JSCMTransfer
import Mathlib.RingTheory.PowerSeries.Basic

open Finset
namespace Q484.JointCrystal

theorem cm_triangle_of_arch_series {K F : Type*} [Field K] [NormedField F]
    (arch : K →+* ℂ) (loc : K →+* F)
    (a b c d : ℕ → K) (q : F)
    (h : PowerSeries.mk (fun i => arch (a i)) * PowerSeries.mk (fun i => arch (b i)) =
      PowerSeries.mk (fun i => arch (c i)) * PowerSeries.mk (fun i => arch (d i))) :
    cm_triangle (fun i => loc (a i) * q^i) (fun i => loc (b i) * q^i) =
      cm_triangle (fun i => loc (c i) * q^i) (fun i => loc (d i) * q^i) := by
  apply cm_weighted_triangle arch loc a b c d q
  intro n
  have hn := congrArg (PowerSeries.coeff n) h
  simpa only [PowerSeries.coeff_mul, PowerSeries.coeff_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range] using hn

end Q484.JointCrystal
