import Q484.HeightFull.PicTotalFill
import Q484.HeightFull.PicTotalBase
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry CategoryTheory.Limits
open AlgebraicGeometry.AffineSpace
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] (C : AbelianVariety K) (L : Over C.variety.left)
    (zero : C.variety.left ⟶ L.left) [IsClosedImmersion zero] (sec : zero ≫ L.hom = 𝟙 _)
    {I : Type*} (U : I → C.variety.left.Opens)
    (j : ∀ i, 𝔸(Unit; (U i).toScheme) ⟶ L.left)
    (H : ∀ i, IsPullback (𝔸(Unit; (U i).toScheme) ↘ (U i).toScheme) (j i) (U i).ι L.hom)
    (hz : ∀ i, (U i).ι ≫ zero =
      homOfVector (𝟙 (U i).toScheme) (fun _ : Unit => 0) ≫ j i)

theorem picTotalReady (cover : ∀ q : C.variety.left, ∃ i, q ∈ U i)
    (R : PicTri (picIdealTotal C L zero).left)
    (base : ∀ {T : Scheme.{0}} {x y z : T ⟶ (picIdealTotal C L zero).left},
      R T x y z → picTriBase C.variety T (x ≫ (picIdealProj C L zero).left)
        (y ≫ (picIdealProj C L zero).left) (z ≫ (picIdealProj C L zero).left))
    (law : ∀ (T : Scheme.{0}) (i l m : I) (f : T ⟶ (U i).toScheme)
      (g : T ⟶ (U l).toScheme) (h : T ⟶ (U m).toScheme),
      picTriBase C.variety T (f ≫ (U i).ι) (g ≫ (U l).ι) (h ≫ (U m).ι) →
      ∃ κ : Γ(T, ⊤)ˣ, ∀ a b : Γ(T, ⊤)ˣ,
        R _ (picGeoChartUnit C L zero sec (U i) (j i) (H i) (hz i) f a).val
          (picGeoChartUnit C L zero sec (U l) (j l) (H l) (hz l) g b).val
          (picGeoChartUnit C L zero sec (U m) (j m) (H m) (hz m) h (κ * a * b)).val)
    (X : Over (Spec (.of K))) (r s : X ⟶ picIdealTotal C L zero) :
    PicTriSolvable (picIdealProj C L zero) R X r s
      ((r ≫ picIdealProj C L zero) * (s ≫ picIdealProj C L zero)) ∧
    PicTriSolvable (picIdealProj C L zero) (picTriRev R) X r s
      ((r ≫ picIdealProj C L zero)⁻¹ * (s ≫ picIdealProj C L zero)) := by
  let π := picIdealProj C L zero
  let x := r ≫ π
  let y := s ≫ π
  have charts (a b : X ⟶ C.variety) (V : X.left.Opens)
      (i l m : I) (f : V.toScheme ⟶ (U i).toScheme)
      (g : V.toScheme ⟶ (U l).toScheme) (h : V.toScheme ⟶ (U m).toScheme)
      (hf : f ≫ (U i).ι = V.ι ≫ a.left) (hg : g ≫ (U l).ι = V.ι ≫ b.left)
      (hh : h ≫ (U m).ι = V.ι ≫ (a*b).left) :
      picTriBase C.variety _ (f ≫ (U i).ι) (g ≫ (U l).ι) (h ≫ (U m).ι) := by
    rw [hf,hg,hh]
    exact picTriBaseNat V.ι _ _ _ ⟨X.hom,a,b,rfl,rfl,rfl⟩
  have fill (a b : X ⟶ C.variety) := picTotalFill C L zero sec U j H hz cover R
    a.left b.left (a*b).left (fun V i l m f g h hf hg hh =>
      law _ i l m f g h (charts a b V i l m f g h hf hg hh))
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro T f z h
    have eq := base h
    rw [Category.assoc,Category.assoc] at eq
    exact picTriBaseMul f x y eq
  · intro t
    obtain ⟨V,ht,p,_⟩ := fill x y t
    obtain ⟨z,_,e⟩ := p (V.ι ≫ r.left) (V.ι ≫ s.left)
      (Category.assoc _ _ _) (Category.assoc _ _ _)
    exact ⟨V,ht,z,e⟩
  · intro T f z h
    have eq := base (x := f ≫ r.left) (y := z) (z := f ≫ s.left) h
    rw [Category.assoc,Category.assoc] at eq
    exact picTriBaseDiv f x y eq
  · intro t
    obtain ⟨V,ht,_,p⟩ := fill x (x⁻¹*y) t
    rw [mul_inv_cancel_left] at p
    obtain ⟨z,_,e⟩ := p (V.ι ≫ r.left) (V.ι ≫ s.left)
      (Category.assoc _ _ _) (Category.assoc _ _ _)
    exact ⟨V,ht,z,e⟩

#print axioms picTotalReady
end Q484.HeightFull
