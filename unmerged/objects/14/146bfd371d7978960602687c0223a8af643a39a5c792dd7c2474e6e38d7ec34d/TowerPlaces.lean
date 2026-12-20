import Mathlib

namespace Q484.QuantTheta

theorem towerPlaces {K F L W I : Type} [Field K] [Field F] [NormedField L]
    [Algebra K F] [Algebra K L] (Kv : W → Type) [∀ w, NormedField (Kv w)]
    (embed : ∀ w, F →+* Kv w) (point : ∀ w, I → Kv w)
    (lift : ∀ w, Kv w →+* L) (x₀ : I → L)
    (isom : ∀ w x, ‖lift w x‖ = ‖x‖)
    (hpoint : ∀ w j, lift w (point w j) = x₀ j)
    (hbase : ∀ w a, lift w (embed w (algebraMap K F a)) = algebraMap K L a) :
    ∃ σ : W → F →ₐ[K] L, (∀ w, Isometry (lift w)) ∧
      (∀ w a, lift w (embed w a) = σ w a) ∧ ∀ w, lift w ∘ point w = x₀ := by
  refine ⟨fun w => { toRingHom := (lift w).comp (embed w), commutes' := hbase w },
    ?_, fun _ _ => rfl, fun w => funext (hpoint w)⟩
  intro w
  apply isometry_iff_dist_eq.mpr
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, isom]

end Q484.QuantTheta
