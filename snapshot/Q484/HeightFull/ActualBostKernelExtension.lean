import Q484.HeightFull.ActualBostKernel

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open Q484.Geometry
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
variable {K : Type} [Field K] {A : AbelianVariety K}
  {X : Over (Spec (.of K))} [GrpObj X] [IsCommMonObj X] (π : X ⟶ A.variety)
  (V : A.variety.left.Opens) (j : 𝔸(Unit; V.toScheme) ⟶ X.left)
  (hj : IsPullback (𝔸(Unit; V.toScheme) ↘ V.toScheme) j V.ι π.left)
  (o : Spec (.of K) ⟶ V.toScheme)
  (ho : o ≫ V.ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left)
  (add : ∀ (T : Over (Spec (.of K))) (z w : Γ(T.left,⊤)),
    actualBostKernelPoint π V j hj o ho T (z+w) =
      actualBostKernelPoint π V j hj o ho T z * actualBostKernelPoint π V j hj o ho T w)

def actualBostKernelMap (T : Over (Spec (.of K))) :
    (Fin 1 → Γ(T.left,⊤)) →+ schemePoints X T where
  toFun v := Additive.ofMul (actualBostKernelPoint π V j hj o ho T (v 0))
  map_add' v w := congrArg Additive.ofMul (add T (v 0) (w 0))
  map_zero' := by
    have h := add T 0 0
    rw [zero_add] at h
    apply Additive.toMul.injective
    change actualBostKernelPoint π V j hj o ho T 0 = 1
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)

def actualBostKernelExtension [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [Smooth π.left] [Surjective π.left] [IsMonHom π] :
    VectorExtension A where
  total := X
  projection := π
  degree := 1
  kernel := actualBostKernelMap π V j hj o ho add
  natural a v := congrArg Additive.ofMul (actualBostKernelNatural π V j hj o ho a (v 0))
  faithful T := by
    intro z w h
    have hx := actualBostKernelFaithful π V j hj o ho T
      (show actualBostKernelPoint π V j hj o ho T (z 0) =
        actualBostKernelPoint π V j hj o ho T (w 0) from congrArg Additive.toMul h)
    funext k
    fin_cases k
    exact hx
  additive _ x y := MonObj.mul_comp x.toMul y.toMul π
  exactness T x := by
    change x.toMul ≫ π = 1 ↔ _
    rw [actualBostKernelExact π V j hj o ho]
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨fun _ => z,congrArg Additive.ofMul hz⟩
    · rintro ⟨z,hz⟩
      exact ⟨z 0,congrArg Additive.toMul hz⟩

#print axioms actualBostKernelExtension
end
end Q484.HeightFull
