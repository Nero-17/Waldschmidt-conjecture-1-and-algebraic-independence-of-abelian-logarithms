import Q484.Crystal.LocalImage23

namespace Q484.Crystal

theorem localVector23 {F D K H J : Type*} [Field F] [NormedField D] [NormedField K]
    [AddCommGroup H] [Module K H] [Fintype J]
    (i : F →+* D) (d : D →+* K) (σ : F →+* K) (hi : DenseRange i)
    (hd : Continuous d) (hs : σ = d.comp i)
    (f : Module.Basis J K H) (z : H) (v : J → D)
    (hz : z = ∑ j, d (v j) • f j) (j : J) :
    f.repr z j ∈ NeroFirstCopy.fixedUniqueClosure σ := by
  classical
  have h : f.coord j z = d (v j) := by
    rw [hz, map_sum]
    simp [Module.Basis.coord_apply, Finsupp.single_apply]
  change f.coord j z ∈ NeroFirstCopy.fixedUniqueClosure σ
  rw [h]
  exact localImage23 i d σ hi hd hs (v j)

#print axioms localVector23
end Q484.Crystal
