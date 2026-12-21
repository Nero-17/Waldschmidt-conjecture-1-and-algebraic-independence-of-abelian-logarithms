import Q484.Main.ExponentialDisk

open CategoryTheory AlgebraicGeometry Q484.Geometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] AbelianVariety.ambientTopology VectorExtension.ambientTopology

variable {K L : Type} [Field K] {A : AbelianVariety K}
    [NontriviallyNormedField L] [Algebra K L] (E : VectorExtension A) {d : ℕ}

theorem jlNSeven_zero_of_local_add
    (exp : (Fin d → L) → E.ambientPoints L)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin d → L) × (Fin d → L)),
      exp (z.1 + z.2) = exp z.1 + exp z.2) :
    exp 0 = 0 := by
  have h : exp 0 = exp 0 + exp 0 := by
    simpa using ha.self_of_nhds
  exact add_left_cancel (h.symm.trans (add_zero (exp 0)).symm)

end
end Q484.Main
