import Q484.Crystal.AffineChart
namespace Q484.JointCrystal
open Q484.Crystal WeierstrassCurve.Affine
open scoped Classical

theorem chainOmegaPair {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] (W : WeierstrassCurve.Affine K)
    (P Q : Point (W.baseChange Ω)) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra K F) (g : F →ₐ[K] Ω)
      (A B : Point (W.baseChange F)), Point.map (W':=W) g A = P ∧ Point.map (W':=W) g B = Q := by
  let coords := fun i : Bool × Bool => affineCoords (W.baseChange Ω) (if i.1 then P else Q) i.2
  let F := IntermediateField.adjoin K (Set.range coords)
  letI : FiniteDimensional K F := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R:=K) x).isIntegral)
  letI : FiniteDimensional ℚ F := Module.Finite.trans ℚ K F
  letI : NumberField F := {}
  have lift (b : Bool) (T : Point (W.baseChange Ω)) (h : (if b then P else Q) = T) :
      ∃ A : Point (W.baseChange F), Point.map (W':=W) F.val A = T := by
    have mem (i : Bool) : affineCoords (W.baseChange Ω) T i ∈ F := by
      rw [← h]
      exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self (f:=coords) (b,i))
    cases T with
    | zero => exact ⟨0,map_zero _⟩
    | some x y ht =>
      let u : F := ⟨x,mem false⟩
      let v : F := ⟨y,mem true⟩
      exact ⟨.some u v ((W.baseChange_nonsingular F.val.injective u v).mp ht),rfl⟩
  obtain ⟨A,hA⟩ := lift true P rfl
  obtain ⟨B,hB⟩ := lift false Q rfl
  exact ⟨F,inferInstance,inferInstance,inferInstance,F.val,A,B,hA,hB⟩

#print axioms chainOmegaPair
end Q484.JointCrystal
