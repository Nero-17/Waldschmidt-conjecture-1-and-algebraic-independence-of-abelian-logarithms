import Q484.MixedSlots.ThreeGridDescentN6
namespace Q484.ChartPhysical
open Q484.Height Q484.JointCrystal Q484.Crystal WeierstrassCurve.Affine
theorem descendThreeBettiN7 {K L M : Type} [Field K] [Field M] [Field L]
    [Algebra K M] [Algebra K L] [Algebra M L] [IsScalarTower K M L]
    [DecidableEq L] [DecidableEq M] [Algebra L ℂ] {N : ℕ} [NeZero N]
    (E : WeierstrassCurve.Affine K) (betti : CurveBetti E L)
    (a : Point (E.baseChange L) → Bool → M)
    (ha : ∀ P, N • P = 0 → ∀ b, algebraMap M L (a P b) = affineCoords _ P b) :
    ∃ basis : killedBy N (Point (E.baseChange M)) ≃+ ZMod N × ZMod N,
      ∀ P, basis P = betti.basis N (NeZero.ne N)
        ⟨Point.map (W':=E) (IsScalarTower.toAlgHom K M L) P.val,by
          change N • _ = 0
          rw [← map_nsmul,show N • P.val = 0 from P.property,map_zero]⟩ := by
  let f := IsScalarTower.toAlgHom K M L
  let g := Point.map (W':=E) f
  let q : killedBy N (Point (E.baseChange M)) →+ killedBy N (Point (E.baseChange L)) :=
    { toFun := fun P => ⟨g P.val, by
        change N • _ = 0
        rw [← map_nsmul,show N • P.val = 0 from P.property,map_zero]⟩
      map_zero' := Subtype.ext (map_zero g)
      map_add' := fun P Q => Subtype.ext (map_add g P.val Q.val) }
  have inj : Function.Injective g := Point.map_injective (W':=E) f
  have surj : Function.Surjective q := by
    rintro ⟨P,hP⟩
    change N • P = 0 at hP
    cases P with
    | zero => exact ⟨0,Subtype.ext (map_zero g)⟩
    | some x y h =>
      let u := a (.some x y h) false
      let v := a (.some x y h) true
      have hx : f u = x := ha _ hP false
      have hy : f v = y := ha _ hP true
      have h' := (E.baseChange_nonsingular f.injective u v).mp (by rw [hx,hy]; exact h)
      have eq : g (.some u v h') = .some x y h := by
        change Point.some (f u) (f v) _ = _
        congr 1
      refine ⟨⟨.some u v h',?_⟩,Subtype.ext eq⟩
      change N • Point.some u v h' = 0
      apply inj
      rw [map_nsmul,eq,hP,map_zero]
  exact ⟨(AddEquiv.ofBijective q ⟨fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h)),surj⟩).trans
    (betti.basis N (NeZero.ne N)),fun _ => rfl⟩
#print axioms descendThreeBettiN7
end Q484.ChartPhysical
