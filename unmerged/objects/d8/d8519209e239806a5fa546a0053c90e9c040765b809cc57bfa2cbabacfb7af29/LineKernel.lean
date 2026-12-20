import Q484.HeightFull.LineProduct

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Height

variable {S : Scheme.{0}} {X Z T : Over S} {J : Type}

def lineBase (D : Over S) : D ⟶ Over.mk (𝟙 S) := Over.homMk D.hom (Category.comp_id _)

theorem lineBase_unique {D : Over S} (a b : D ⟶ Over.mk (𝟙 S)) : a = b := by
  apply Over.OverMorphism.ext
  simpa using (Over.w a).trans (Over.w b).symm

variable (π : X ⟶ Z) (L : J → Over Z.left) (lp : ∀ j, Over.mk π.left ⟶ L j)
    (lf : IsLimit (Fan.mk (f := L) (Over.mk π.left) lp))
    {M : J → Over S} (tp : ∀ j, T ⟶ M j) (tf : IsLimit (Fan.mk (f := M) T tp))
    (incl : ∀ j, M j ⟶ lineFactor Z (L j)) (t : ∀ j, M j ⟶ Over.mk (𝟙 S))
    {zero : Over.mk (𝟙 S) ⟶ Z}
    (sq : ∀ j, IsPullback (incl j) (t j) (lineProjection Z (L j)) zero)

include lf tf sq in
theorem lineProduct_kernel :
    ∃ c : T ⟶ X, IsPullback c (lineBase T) π zero ∧
      ∀ j, c ≫ lineComponent π (lp j) = tp j ≫ incl j := by
  obtain ⟨c,hc,hpr⟩ := lineProduct_lift π L lp lf (lineBase T ≫ zero)
    (fun j => tp j ≫ incl j) (fun j => by
      rw [Category.assoc,(sq j).w,← Category.assoc,lineBase_unique (tp j ≫ t j) (lineBase T)])
  refine ⟨c,?_,hpr⟩
  let u (s : PullbackCone π zero) (j : J) : s.pt ⟶ M j :=
    (sq j).lift (s.fst ≫ lineComponent π (lp j)) s.snd (by
      rw [Category.assoc,lineComponent_projection,s.condition])
  have hu (s : PullbackCone π zero) (j : J) :
      u s j ≫ incl j = s.fst ≫ lineComponent π (lp j) := (sq j).lift_fst _ _ _
  let v (s : PullbackCone π zero) := Fan.IsLimit.lift tf (u s)
  have hv (s : PullbackCone π zero) (j : J) : v s ≫ tp j = u s j :=
    Fan.IsLimit.fac tf (u s) j
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hc v ?_ (fun _ => lineBase_unique _ _) ?_)
  · intro s
    apply lineProduct_ext π L lp lf
    · rw [Category.assoc,hc,← Category.assoc,lineBase_unique (v s ≫ lineBase T) s.snd,s.condition]
    · intro j
      rw [Category.assoc,hpr,← Category.assoc,hv,hu]
  · intro s m hm _
    apply tf.hom_ext
    rintro ⟨j⟩
    change m ≫ tp j = v s ≫ tp j
    apply (sq j).hom_ext
    · rw [hv,hu,Category.assoc,← hpr,← Category.assoc,hm]
    · exact lineBase_unique _ _

end Q484.Height
