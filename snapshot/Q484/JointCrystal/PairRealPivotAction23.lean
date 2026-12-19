import Q484.JointCrystal.ManyPairAffineDescend
open CategoryTheory AlgebraicGeometry Q484.Readout
namespace Q484.JointCrystal
open Q484.Height Q484.Geometry Q484.Division Q484.AddChange Q484.Projection.ProjectiveChart WeierstrassCurve.Affine
open scoped Classical CategoryTheory.MonObj
attribute [local instance] sectionAlgebra weierstrassAction
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

theorem pairRealPivotAction23 {K D : Type} [Field K] [NumberField K] [Field D]
    [Algebra K D] [DecidableEq D]
    (M : ManyNodeVectorModel K) (W : WeierstrassCurve.Affine K)
    (b : M.A.pointsOver D ≃+ Point (W.baseChange D))
    (compat : ∀ z x y h, b z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum D) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
    (g : D ≃ₐ[K] D) (z : M.A.pointsOver D) :
    b (g • z) = g • b z := by
  change b (g • z) = Point.map (W' := W) g.toAlgHom (b z)
  cases hz : b z with
  | zero =>
    have h : z = 0 := b.injective (hz.trans (map_zero b).symm)
    rw [h, smul_zero, map_zero]
    exact (map_zero (Point.map (W' := W) g.toAlgHom)).symm
  | some x y h =>
    obtain ⟨ha,ea⟩ := compat z x y h hz
    cases hw : b (g • z) with
    | zero =>
      have h0 : g • z = 0 := b.injective (hw.trans (map_zero b).symm)
      have h1 := congrArg (fun t : M.A.pointsOver D => g⁻¹ • t) h0
      change g⁻¹ • (g • z) = g⁻¹ • (0 : M.A.pointsOver D) at h1
      rw [inv_smul_smul, smul_zero] at h1
      rw [h1, map_zero] at hz
      cases hz
    | some u v h' =>
      obtain ⟨hc,ec⟩ := compat _ _ _ _ hw
      have coord (j : Fin 3) : g.toAlgHom (pivotRatios M.e 2 z ha j) =
          pivotRatios M.e 2 (g • z) hc j :=
        change_eval g.toAlgHom _ z.toMul ha hc _
      have hx : g.toAlgHom x = u := by
        have e := coord 0
        rw [ea,ec] at e
        exact e
      have hy : g.toAlgHom y = v := by
        have e := coord 1
        rw [ea,ec] at e
        exact e
      subst u
      subst v
      rfl

#print axioms pairRealPivotAction23
end Q484.JointCrystal
