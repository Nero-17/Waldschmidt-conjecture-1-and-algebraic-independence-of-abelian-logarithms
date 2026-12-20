import Q484.HeightFull.ActualBostKernelVVV
import Q484.HeightFull.ActualVectorAtlasGroupOver

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineSpace
open MonoidalCategory CartesianMonoidalCategory Q484.Geometry ActualVectorAtlas
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {X : Scheme.{0}} (π : X ⟶ A.variety.left)
    {U V : A.variety.left.Opens}
    {i : 𝔸(Unit; U.toScheme) ⟶ X} {j : 𝔸(Unit; V.toScheme) ⟶ X}
    (hj : IsPullback (𝔸(Unit; V.toScheme) ↘ V.toScheme) j V.ι π)
    (o : Spec (.of K) ⟶ V.toScheme)
    (ho : o ≫ V.ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left)

theorem actualBostKernelPull
    (O : (Limits.pullback A.variety.hom A.variety.hom).Opens)
    (c : BaseCorrection U V A.variety.hom O)
    (f g q : O.toScheme ⟶ V.toScheme)
    (first : c.first = .inr f) (second : c.secondInput = .inr g)
    (hf : f ≫ V.ι = O.ι ≫ (Limits.pullback.fst A.variety.hom A.variety.hom))
    (p : Spec (.of K) ⟶ O.toScheme)
    (hp : p ≫ O.ι = (lift (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety)
      (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety)).left)
    (atZero : ∀ t : Spec (.of K) ⟶ O.toScheme, t ≫ f = o → t.appTop c.value = 0) :
    let Y := Over.mk (π ≫ A.variety.hom)
    let proj : Y ⟶ A.variety := Over.homMk π rfl
    let L := (pairBase π A.variety.hom) ⁻¹ᵁ O
    ∀ (m : Y ⊗ Y ⟶ Y), m ≫ proj = (fst Y Y ≫ proj) * (snd Y Y ≫ proj) →
    ∀ (a : L.toScheme ⟶ O.toScheme) (ha : a ≫ O.ι = L.ι ≫ pairBase π A.variety.hom),
    (∃ z, Computes i j (pullCorrection π A.variety.hom (L := L) c a ha) z ∧
      L.ι ≫ m.left = homOfVector (a ≫ q) (fun _ : Unit => z) ≫ j) →
    ∀ (T : Over (Spec (.of K))) (x y : Γ(T.left,⊤)),
      actualBostKernelPoint proj V j hj o ho T (x+y) =
        plus m (actualBostKernelPoint proj V j hj o ho T x)
          (actualBostKernelPoint proj V j hj o ho T y) := by
  intro Y proj L m base a ha H T x y
  obtain ⟨z,comp,out⟩ := H
  have hk : (lift (fst Y Y ≫ proj) (snd Y Y ≫ proj)).left = pairBase π A.variety.hom := by
    apply Limits.pullback.hom_ext
    · unfold pairBase
      rw [Limits.pullback.lift_fst]
      exact congrArg (fun t => t.left) (lift_fst (fst Y Y ≫ proj) (snd Y Y ≫ proj))
    · unfold pairBase
      rw [Limits.pullback.lift_snd]
      exact congrArg (fun t => t.left) (lift_snd (fst Y Y ≫ proj) (snd Y Y ≫ proj))
  refine actualBostKernelAtZero (A:=A) (X:=Y) (U₀:=U) (V₀:=V) (i:=i) (j:=j)
    proj hj o ho m base (B:=L) (pullCorrection π A.variety.hom (L:=L) c a ha)
    z comp (a ≫ f) (a ≫ g) (a ≫ q) ?_ ?_ out O ?_ a ?_ p hp f hf c.value atZero rfl T x y
  · simp only [pullCorrection,first,restrictInput]
  · simp only [pullCorrection,second,restrictInput]
  · rw [hk]
  · rw [hk]; exact ha

#print axioms actualBostKernelPull
end Q484.HeightFull
