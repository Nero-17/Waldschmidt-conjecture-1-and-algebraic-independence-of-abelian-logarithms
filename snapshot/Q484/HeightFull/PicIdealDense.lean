import Q484.HeightFull.PicIdealRegular
import Q484.HeightFull.DescendDense
import Q484.HeightFull.ActionPolarTriple

namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {C : AbelianVariety K}
    {e : C.variety.left ⟶ space (Fin 3) K} [IsClosedImmersion e]
    {W : WeierstrassCurve.Affine ℂ} [W.IsElliptic]

theorem picIdealDense (x : C.points) (hx : x ≠ 0)
    (b : K) (u : C.pointsOver ℂ ≃+ W.Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (h₃ : W.a₃ = 0) (h₆ : W.a₆ = algebraMap K ℂ b) :
    (0 : C.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b ∧
    ∀ V : C.variety.left.Opens, ∀ h : V ≤ actionPolarOpen e b,
      (0 : C.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V →
      IsDomain Γ((vectorOpen C V).left, ⊤) ∧
      (vectorOpenLE C h).left.appTop (actionPolarParam e b) ≠ 0 := by
  have origin := actionPolarOrigin e b u rep 0
  refine ⟨origin, ?_⟩
  let z := restrictPoints C.variety (fieldPointArrow K ℂ) x
  have hz : z ≠ 0 := (map_ne_zero_iff _ (fieldPoints_injective K ℂ C.variety)).mpr hx
  have away := actionPolarAwayMem C 0
  simp only [map_zero] at away
  haveI := Q484.Projection.abelian_integral C
  let V := actionPolarOpen e b ⊓ actionPolarAway C 0
  have hn : (V : Set C.variety.left).Nonempty := by
    obtain ⟨p,_,hp,hq⟩ :=
      (show IsPreirreducible (Set.univ : Set C.variety.left) from PreirreducibleSpace.isPreirreducible_univ)
        (actionPolarOpen e b) (actionPolarAway C 0)
        (actionPolarOpen e b).isOpen (actionPolarAway C 0).isOpen
        ⟨_,Set.mem_univ _,origin⟩ ⟨_,Set.mem_univ _,(away z).mpr hz⟩
    exact ⟨p,hp,hq⟩
  obtain ⟨_,hp,⟨q,rfl⟩⟩ := (descendDense ℂ C.variety).inter_open_nonempty _ V.isOpen hn
  let y : C.pointsOver ℂ := Additive.ofMul q
  have hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V := hp
  intro U h hu
  exact picIdealRegular e b u rep h₃ h₆ y hy.1 ((away y).mp hy.2) h ⟨⟨_,hu⟩⟩

#print axioms picIdealDense
end Q484.HeightFull
