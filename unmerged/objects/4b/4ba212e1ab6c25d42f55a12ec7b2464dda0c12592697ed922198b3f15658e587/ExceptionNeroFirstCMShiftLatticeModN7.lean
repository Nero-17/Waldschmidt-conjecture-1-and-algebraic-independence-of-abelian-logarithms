import Q484.Crystal.ExceptionNeroFirstCMShiftLatticeReadN7

namespace Q484.Crystal.NeroFirstCopy

theorem firstCMShiftLatticeModN7 {O K L H : Type} [CommRing O] [CommRing K]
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

#print axioms firstCMShiftLatticeModN7

set_option maxHeartbeats 7200000
set_option backward.isDefEq.respectTransparency true

theorem firstCMShiftLatticeModReadN7 {O R L H : Type} [CommRing O] [CommRing R]
    [Algebra O R] [AddCommGroup L] [Module O L] [AddCommGroup H] [Module R H]
    (b : (O × O) ≃ₗ[O] L) (T : Module.End O L)
    (ζ : R) (hz : ζ^2+ζ+1=0) [(firstCMCurve ζ).IsElliptic]
    (n : ℕ) (hn : (3:R)^n=0) (U : Module.End R H) (j : L →ₛₗ[algebraMap O R] H) :
    let W := firstCMCurve ζ
    let F := Classical.choose (firstCMShiftReal ζ hz)
    let Y := kahlerChartSquare R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
    ∀ c : H ≃ₗ[R] Y.H1,
    let b₀ := ((traceTransportBasis W).equiv.trans
      (curveCechForms R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W))).trans c.symm
    (∀ z : LinearMap.ker Y.next,
      c (U (c.symm (firstPDMk Y z))) = firstPDMk Y (F.cycles () () z)) →
    j (b (1,0)) = b₀ (1,0) → j (b (0,1)) = b₀ (0,1) →
    j (T (b (1,0))) = U (j (b (1,0))) → j (T (b (0,1))) = U (j (b (0,1))) →
    firstCMShiftReadN7 ζ hz n hn
      ((traceTransportRowMatrix (b.symm.toLinearMap.comp (T.comp b.toLinearMap))).map
        (algebraMap O R)) := by
  intro W F Y c b₀ act j₀ j₁ t₀ t₁
  exact firstCMShiftLatticeReadN7 ζ hz n hn _ U c act
    (firstCMShiftLatticeModN7 b b₀ j T U j₀ j₁ t₀ t₁)

#print axioms firstCMShiftLatticeModReadN7
end Q484.Crystal.NeroFirstCopy
