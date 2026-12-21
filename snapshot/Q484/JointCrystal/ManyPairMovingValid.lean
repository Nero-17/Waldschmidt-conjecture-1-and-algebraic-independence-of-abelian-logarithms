import Q484.JointCrystal.ManyPairGridSafe

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height WeierstrassCurve.Affine Finset
open scoped Classical
variable {S : Type} [Fintype S] [DecidableEq S] {d : ℕ} (h : Fin d ≃ Letter S)
    (N : ℕ) [NeZero N]
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {W : Option S → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (W i) Ω)
    (F : IntermediateField K Ω) [DecidableEq F] (pts : (Fin d → ZMod N) → ManyNodePoints W F N)
    (hpts : ∀ y i j, Point.map (W' := W i) (IsScalarTower.toAlgHom K F Ω) (pts y i j).val =
      (manyNodeDecode betti N (y ∘ h.symm) i j).val)
include hpts
theorem manyPairMovingValid (y : Fin d → ZMod N) :
    manyPairValid pts y ↔ ∀ i j, (fun r => manyNodeFrame N (y ∘ h.symm) i r j) ≠ 0 := by
  unfold manyPairValid
  refine forall_congr' fun i => forall_congr' fun j => not_congr ?_
  let e := (betti i).basis N (NeZero.ne N)
  constructor
  · intro zero
    have he : manyNodeDecode betti N (y ∘ h.symm) i j = 0 := by
      apply Subtype.ext
      rw [← hpts,zero,map_zero]
      rfl
    change e.symm (y (h.symm (i,0,j)), y (h.symm (i,1,j))) = 0 at he
    have pair := congrArg e he
    rw [AddEquiv.apply_symm_apply,map_zero] at pair
    funext r
    fin_cases r
    · exact congrArg Prod.fst pair
    · exact congrArg Prod.snd pair
  · intro zero
    apply Point.map_injective (W' := W i) (IsScalarTower.toAlgHom K F Ω)
    rw [hpts,map_zero]
    change (e.symm (y (h.symm (i,0,j)), y (h.symm (i,1,j)))).val = 0
    have pair : (y (h.symm (i,0,j)), y (h.symm (i,1,j))) = (0 : ZMod N × ZMod N) :=
      Prod.ext (congrFun zero 0) (congrFun zero 1)
    rw [pair,map_zero]
    rfl

theorem manyPairMovingValidPair (y : Fin d → ZMod N) :
    manyPairValid pts y ↔ ∀ i j,
      (manyNodeFrame N (y ∘ h.symm) i 0 j,manyNodeFrame N (y ∘ h.symm) i 1 j) ≠
        (0 : ZMod N × ZMod N) := by
  rw [manyPairMovingValid h N betti F pts hpts y]
  refine forall_congr' fun i => forall_congr' fun j => not_congr ?_
  constructor
  · intro zero
    exact Prod.ext (congrFun zero 0) (congrFun zero 1)
  · intro zero
    funext r
    fin_cases r
    · exact congrArg Prod.fst zero
    · exact congrArg Prod.snd zero
#print axioms manyPairMovingValid
#print axioms manyPairMovingValidPair
end Q484.JointCrystal
