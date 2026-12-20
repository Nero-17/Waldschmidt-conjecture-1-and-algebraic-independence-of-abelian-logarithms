import Q484.HeightFull.PicGeoValid
import Q484.HeightFull.VectorOpenInverseComplex
import Q484.HeightFull.PicIdealSeparate
import Q484.HeightFull.ActionPolarParam
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)

variable {W : WeierstrassCurve.Affine ℂ} [W.IsElliptic]
    (u : C.pointsOver ℂ ≃+ W.Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)

include rep in
theorem picGeoAwayNe {V : C.variety.left.Opens} {s : C.pointsOver ℂ → ℂ}
    {f : Γ((vectorOpen C V).left, ⊤)} (hf : PicGeoValid e b V s f)
    (y : C.pointsOver ℂ) (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V) (hn : y ≠ 0) :
    ev (vectorOpenPoint C V y hy) f ≠ 0 := by
  rcases hf.2 with ⟨_,rfl⟩ | ⟨h,hs,_⟩
  · rw [map_one]
    exact one_ne_zero
  intro hz
  apply hn
  apply (picIdealSeparate e u rep h y hy).mp
  have aux (a : Γ((vectorOpen C V).left, ⊤))
      (ha : a ∈ Ideal.span ({f} : Set Γ((vectorOpen C V).left, ⊤))) :
      ev (vectorOpenPoint C V y hy) a = 0 := by
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul,hz,zero_mul]
  constructor
  · apply aux
    rw [← hs]
    exact Ideal.subset_span (Set.mem_insert _ _)
  · apply aux
    rw [← hs]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

include rep in
theorem picGeoAwayUnit {V D : C.variety.left.Opens} {s : C.pointsOver ℂ → ℂ}
    {f : Γ((vectorOpen C V).left, ⊤)} (hf : PicGeoValid e b V s f)
    (h : D ≤ V) (ha : D ≤ actionPolarAway C 0) :
    IsUnit ((vectorOpenLE C h).left.appTop f) := by
  have hsub : D ≤ V.ι ''ᵁ (V.toScheme.basicOpen f) := by
    apply vectorOpenComplexLE C
    intro y hy
    have hn := (actionPolarAwayMem C 0 y).mp (ha hy)
    rw [map_zero] at hn
    let p : Spec (.of ℂ) ⟶ V.toScheme := (vectorOpenPoint C V y (h hy)).left
    have hp : p ≫ V.ι = y.toMul.left :=
      congrArg (fun z => z.left) (vectorOpenPoint_fac C V y (h hy))
    refine ⟨p (⊥ : PrimeSpectrum ℂ),?_,?_⟩
    · have hu := (isUnit_iff_ne_zero.mpr (picGeoAwayNe e b u rep hf y (h hy) hn)).map
        (Scheme.ΓSpecIso (.of ℂ)).inv.hom
      have hu' : IsUnit (p.appTop f) := by
        have hid := ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of ℂ)).hom_inv_id (p.appTop f)
        simp only [ConcreteCategory.comp_apply,ConcreteCategory.id_apply] at hid
        rw [← hid]
        exact hu
      change (⊥ : PrimeSpectrum ℂ) ∈ p ⁻¹ᵁ V.toScheme.basicOpen f
      erw [Scheme.preimage_basicOpen_top p f,Scheme.basicOpen_of_isUnit _ hu']
      trivial
    · exact congrArg (fun q : Spec (.of ℂ) ⟶ C.variety.left => q (⊥ : PrimeSpectrum ℂ)) hp
  let i := (vectorOpenLE C h).left
  apply D.toScheme.toRingedSpace.isUnit_of_isUnit_germ ⊤ (i.appTop f)
  intro x hx
  apply (D.toScheme.mem_basicOpen (i.appTop f) x hx).mp
  erw [← Scheme.preimage_basicOpen_top i f]
  change i x ∈ V.toScheme.basicOpen f
  rw [← V.ι.preimage_image_eq (V.toScheme.basicOpen f)]
  change (i ≫ V.ι) x ∈ V.ι ''ᵁ V.toScheme.basicOpen f
  have hi : i ≫ V.ι = D.ι := Scheme.homOfLE_ι _ h
  rw [hi]
  exact hsub x.property
#print axioms picGeoAwayNe
#print axioms picGeoAwayUnit
end Q484.HeightFull
