import Q484.Crystal.TraceTransportRowMatrix

namespace Q484.Crystal.NeroFirstCopy

theorem firstCMShiftLatticeBaseN7 {O K L H : Type} [CommRing O] [Field K]
    [Algebra O K] [AddCommGroup L] [Module O L] [AddCommGroup H] [Module K H]
    (b : (O × O) ≃ₗ[O] L) (g : (K × K) ≃ₗ[K] H)
    (j : L →ₛₗ[algebraMap O K] H) (T : Module.End O L) (U : Module.End K H)
    (j₀ : j (b (1,0)) = g (1,0)) (j₁ : j (b (0,1)) = g (0,1))
    (t₀ : j (T (b (1,0))) = U (j (b (1,0))))
    (t₁ : j (T (b (0,1))) = U (j (b (0,1)))) :
    (traceTransportRowMatrix (b.symm.toLinearMap.comp (T.comp b.toLinearMap))).map
      (algebraMap O K) = traceTransportRowMatrix
        (g.symm.toLinearMap.comp (U.comp g.toLinearMap)) := by
  have coord (x : O × O) :
      j (b x) = g (algebraMap O K x.1, algebraMap O K x.2) := by
    have e : x = x.1 • ((1,0) : O × O) + x.2 • ((0,1) : O × O) := by
      ext <;> simp
    calc
      j (b x) = j (b (x.1 • ((1,0) : O × O) + x.2 • ((0,1) : O × O))) :=
        congrArg (fun y => j (b y)) e
      _ = _ := by
        rw [b.map_add,b.map_smul,b.map_smul,j.map_add,j.map_smulₛₗ,j.map_smulₛₗ,j₀,j₁]
        have ek (a c : K) : a • ((1,0) : K × K) + c • ((0,1) : K × K) = (a,c) := by
          ext <;> simp
        simpa only [map_add,map_smul] using
          congrArg g (ek (algebraMap O K x.1) (algebraMap O K x.2))
  apply traceTransportRowMatrix_map
  intro x
  apply g.injective
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  rw [← coord,← coord,b.apply_symm_apply]
  have e : x = x.1 • ((1,0) : O × O) + x.2 • ((0,1) : O × O) := by
    ext <;> simp
  rw [e]
  simp only [map_add,map_smul,map_smulₛₗ,t₀,t₁]

#print axioms firstCMShiftLatticeBaseN7
end Q484.Crystal.NeroFirstCopy
