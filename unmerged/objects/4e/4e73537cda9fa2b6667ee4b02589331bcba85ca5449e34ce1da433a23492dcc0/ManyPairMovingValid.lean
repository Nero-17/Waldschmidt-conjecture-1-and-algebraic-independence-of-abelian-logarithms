import Q484.JointCrystal.ManyPairLocalMask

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
  rw [manyPairValidChart h N betti F pts hpts y]
  constructor
  · intro good i j zero
    exact good (mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨mem_univ _,zero⟩⟩)
  · intro good bad
    obtain ⟨⟨i,j⟩,_,zero⟩ := mem_biUnion.mp bad
    exact good i j (mem_filter.mp zero).2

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
