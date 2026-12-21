import Q484.Crystal.ExceptionNeroFirstPeriodLog

namespace Q484.MixedSlots
open Filter Topology Q484.Crystal.NeroFirstCopy

theorem firstPeriodVeluPer {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (ex : ℂ × ℂ →+ G) (ey : ℂ × ℂ →+ H) (f : G →+ H)
    (df : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ))
    (u : ℂ × ℂ → ℂ × ℂ) (hu : u 0 = 0)
    (hd : HasFDerivAt u df.toContinuousLinearMap 0)
    (discrete : ∀ᶠ y in 𝓝 (0 : ℂ × ℂ), ey y = 0 → y = 0)
    (lift : ∀ᶠ v in 𝓝 (0 : ℂ × ℂ), ey (u v) = f (ex v)) :
    ∀ z, ex z = 0 → ey (df z) = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(df (1,0)).1,(df (0,1)).1; (df (1,0)).2,(df (0,1)).2]
  have matrix (v : ℂ × ℂ) :
      df v = (A 0 0*v.1 + A 0 1*v.2,A 1 0*v.1 + A 1 1*v.2) := by
    have decomp : v = v.1 • ((1,0) : ℂ × ℂ) + v.2 • ((0,1) : ℂ × ℂ) := by
      ext <;> simp
    calc
      df v = df (v.1 • ((1,0) : ℂ × ℂ) + v.2 • ((0,1) : ℂ × ℂ)) := congrArg df decomp
      _ = _ := by
        rw [map_add, map_smul, map_smul]
        ext <;> simp [A, mul_comm]
  intro z hz
  have h := firstPeriodLog ex ey f A u df.toContinuousLinearMap hu hd matrix
    discrete lift z.1 z.2
  rw [matrix z, h]
  change f (ex z) = 0
  rw [hz,map_zero]

#print axioms firstPeriodVeluPer
end Q484.MixedSlots
