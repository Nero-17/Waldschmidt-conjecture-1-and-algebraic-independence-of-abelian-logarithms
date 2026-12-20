import Q484.Crystal.ExceptionNeroFirstPeriodDerivative
import Q484.Crystal.ExceptionNeroFirstPeriodLocal

namespace Q484.Crystal.NeroFirstCopy
open Filter Topology

theorem firstPeriodLog {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (e : ℂ × ℂ →+ G) (e' : ℂ × ℂ →+ H) (f : G →+ H)
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (u : ℂ × ℂ → ℂ × ℂ) (D : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))
    (hu : u 0 = 0) (hd : HasFDerivAt u D 0)
    (matrix : ∀ v, D v = (A 0 0*v.1 + A 0 1*v.2,A 1 0*v.1 + A 1 1*v.2))
    (discrete : ∀ᶠ y in 𝓝 (0 : ℂ × ℂ), e' y = 0 → y = 0)
    (lift : ∀ᶠ v in 𝓝 (0 : ℂ × ℂ), e' (u v) = f (e v)) :
    ∀ z w, e' (A 0 0*z + A 0 1*w,A 1 0*z + A 1 1*w) = f (e (z,w)) := by
  have twice : Tendsto (fun v : ℂ × ℂ => v + v) (𝓝 0) (𝓝 0) := by
    have ti : Tendsto (fun v : ℂ × ℂ => v) (𝓝 0) (𝓝 0) := tendsto_id
    simpa only [zero_add] using ti.add ti
  have ct : Tendsto u (𝓝 0) (𝓝 0) := by
    simpa only [hu] using hd.continuousAt.tendsto
  have err : Tendsto (fun v => u (v+v) - (u v + u v)) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, zero_add, sub_zero] using (ct.comp twice).sub (ct.add ct)
  have double : ∀ᶠ v in 𝓝 (0 : ℂ × ℂ), u (v+v) = u v + u v := by
    filter_upwards [err.eventually discrete, lift, twice.eventually lift] with v hz hv hvv
    apply sub_eq_zero.mp
    apply hz
    rw [map_sub, map_add, hvv, hv, map_add, map_add, sub_self]
  apply firstPeriodLocal e e' f A
  filter_upwards [firstPeriodDerivative u D hd double, lift] with v he hv
  rw [← matrix v, ← he, hv]

#print axioms firstPeriodLog
end Q484.Crystal.NeroFirstCopy

