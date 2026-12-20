import Q484.Spread.GroupExtensionPoints
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
namespace Q484.Height

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {S T : Scheme} (f : T ⟶ S) {X Y Z D : Over S}

def baseChangeFan {I : Type} (pr : I → (Z ⟶ Y))
    (fan : IsLimit (Fan.mk (f := fun _ : I => Y) Z pr)) :
    IsLimit (Fan.mk (f := fun _ : I => (Over.pullback f).obj Y)
      ((Over.pullback f).obj Z) (fun i => (Over.pullback f).map (pr i))) :=
  isLimitFanMkObjOfIsLimit (Over.pullback f) (fun _ : I => Y) pr fan

theorem baseChangeSections (π : X ⟶ Z)
    (sections : ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ X.left, s ≫ π.left = U.ι) :
    ∀ y : ((Over.pullback f).obj Z).left,
      ∃ U : ((Over.pullback f).obj Z).left.Opens, y ∈ U ∧
        ∃ s : U.toScheme ⟶ ((Over.pullback f).obj X).left,
          s ≫ ((Over.pullback f).map π).left = U.ι := by
  intro y
  let q : ((Over.pullback f).obj Z).left ⟶ Z.left := pullback.fst Z.hom f
  obtain ⟨U, hy, s, hs⟩ := sections (q y)
  let V := q ⁻¹ᵁ U
  have h : V.ι ≫ q = (q.resLE U V le_rfl ≫ s) ≫ π.left := by
    rw [Category.assoc, hs, Scheme.Hom.resLE_comp_ι]
  exact ⟨V, hy, (Q484.Spread.baseChangeSquare f π).lift _ _ h,
    (Q484.Spread.baseChangeSquare f π).lift_fst _ _ h⟩

theorem baseChangeKernel [GrpObj Z] [IsCommMonObj Z] (π : X ⟶ Z) (incl : D ⟶ X)
    (t : D ⟶ Over.mk (𝟙 S)) (sq : IsPullback incl t π 1)
    {D' : Over T} (e : D' ≅ (Over.pullback f).obj D) :
    IsPullback (e.hom ≫ (Over.pullback f).map incl)
      (e.hom ≫ (Over.pullback f).map t ≫ (Functor.Monoidal.εIso (Over.pullback f)).inv)
      ((Over.pullback f).map π) η[(Over.pullback f).obj Z] := by
  refine (sq.map (Over.pullback f)).of_iso' e (Iso.refl _)
    (Functor.Monoidal.εIso (Over.pullback f)) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · rw [Functor.map_one, MonObj.comp_one, Iso.refl_hom, Category.comp_id]

#check Functor.map_one
#check MonObj.one_comp
end Q484.Height
