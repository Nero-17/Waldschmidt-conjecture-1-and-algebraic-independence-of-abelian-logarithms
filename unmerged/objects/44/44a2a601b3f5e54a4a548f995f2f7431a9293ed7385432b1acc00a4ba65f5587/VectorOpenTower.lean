import Q484.HeightFull.VectorOpenLocalization
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {K : Type} [Field K]
noncomputable abbrev vectorOpenAlgebra (T : Over (Spec (.of K))) : Algebra K Γ(T.left,⊤) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ T.hom.appTop).hom.toAlgebra

theorem vectorOpenTower (A : AbelianVariety K)
    (O V : A.variety.left.Opens) (hV : V ≤ O) (ho : IsAffineOpen O)
    (h : Γ((vectorOpen A O).left,⊤)) (eV : V = O.ι ''ᵁ (O.toScheme.basicOpen h)) :
    letI := vectorOpenAlgebra (vectorOpen A O)
    letI := vectorOpenAlgebra (vectorOpen A V)
    letI := (vectorOpenLE A hV).left.appTop.hom.toAlgebra
    IsScalarTower K Γ((vectorOpen A O).left,⊤) Γ((vectorOpen A V).left,⊤) ∧
    IsLocalization.Away h Γ((vectorOpen A V).left,⊤) ∧
    ∀ k : K, algebraMap K Γ((vectorOpen A V).left,⊤) k = baseConstant (vectorOpen A V) k := by
  letI := vectorOpenAlgebra (vectorOpen A O)
  letI := vectorOpenAlgebra (vectorOpen A V)
  letI := (vectorOpenLE A hV).left.appTop.hom.toAlgebra
  refine ⟨IsScalarTower.of_algebraMap_eq ?_,?_,fun _ => rfl⟩
  · intro k
    change (vectorOpen A V).hom.appTop ((Scheme.ΓSpecIso (.of K)).inv k) =
      ((vectorOpenLE A hV).left ≫ (vectorOpen A O).hom).appTop ((Scheme.ΓSpecIso (.of K)).inv k)
    rw [Over.w]
  · haveI : IsAffine O.toScheme := ho
    apply vectorOpenLoc (A.variety.left.homOfLE hV) h
    rw [← O.ι.preimage_image_eq (O.toScheme.basicOpen h),← eV]
    ext x
    constructor
    · intro hx
      let y : V.toScheme := ⟨x.val,hx⟩
      refine ⟨y,trivial,?_⟩
      apply O.ι.isOpenEmbedding.injective
      exact congrArg (fun f : V.toScheme ⟶ A.variety.left => f y)
        (Scheme.homOfLE_ι A.variety.left hV)
    · rintro ⟨y,_,rfl⟩
      change (A.variety.left.homOfLE hV ≫ O.ι) y ∈ V
      rw [Scheme.homOfLE_ι]
      exact y.property

#print axioms vectorOpenTower
end Q484.HeightFull

