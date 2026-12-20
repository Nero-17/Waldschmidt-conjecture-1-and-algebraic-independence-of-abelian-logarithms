import Q484.HeightFull.ActionPolarParam
import Q484.HeightFull.VectorOpenField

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
theorem picIdealRegular (h₃ : W.a₃ = 0) (h₆ : W.a₆ = algebraMap K ℂ b)
    (y : C.pointsOver ℂ) (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b)
    (hne : y ≠ 0) {V : C.variety.left.Opens} (hV : V ≤ actionPolarOpen e b)
    (hv : Nonempty V) :
    IsDomain Γ((vectorOpen C V).left, ⊤) ∧
      (vectorOpenLE C hV).left.appTop (actionPolarParam e b) ≠ 0 := by
  refine ⟨vectorOpenDomain C V hv, ?_⟩
  haveI := Q484.Projection.abelian_integral C
  let O := actionPolarOpen e b
  let D := O.toScheme.basicOpen (actionPolarParam e b)
  have hm := (vectorOpenBasicEval C O (O.ι ''ᵁ D) (actionPolarParam e b) rfl y hy).mp
    (actionPolarNonzero e b u rep h₃ h₆ y hy hne)
  obtain ⟨x,_,hx,hD⟩ := (show IsPreirreducible (Set.univ : Set C.variety.left) from PreirreducibleSpace.isPreirreducible_univ)
    V (O.ι ''ᵁ D) V.isOpen (O.ι ''ᵁ D).isOpen ⟨hv.some.val,Set.mem_univ _,hv.some.property⟩ ⟨_,Set.mem_univ _,hm⟩
  let f := (vectorOpenLE C hV).left
  have hf : f ≫ O.ι = V.ι := Scheme.homOfLE_ι _ hV
  have hp : (⟨x,hx⟩ : V) ∈ f ⁻¹ᵁ D := by
    change f ⟨x,hx⟩ ∈ D
    rw [← O.ι.preimage_image_eq D]
    change (f ≫ O.ι) ⟨x,hx⟩ ∈ O.ι ''ᵁ D
    rw [hf]
    exact hD
  intro he
  change (⟨x,hx⟩ : V) ∈ f ⁻¹ᵁ ((vectorOpen C O).left.basicOpen (actionPolarParam e b)) at hp
  erw [Scheme.preimage_basicOpen_top, show f.appTop (actionPolarParam e b) = 0 from he,
    Scheme.basicOpen_zero] at hp
  exact hp

#print axioms picIdealRegular
open Q484.HeightGrid Filter Topology

include rep in
theorem picIdealPoint (l : ℂ →+ C.pointsOver ℂ)
    {S D X Y ζ : ℂ → ℂ} (d : SlopeDisc S D X Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (near : ∀ᶠ t in 𝓝[≠] (0 : ℂ), Y t ≠ 0 →
      ∃ h : (l t).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
        pivotRatios e 1 (l t) h = ![2 * X t / Y t,1,2 / Y t]) :
    ∃ y : C.pointsOver ℂ, y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b ∧ y ≠ 0 := by
  obtain ⟨h₀,p₀⟩ := markedSelfArchCoords e u rep l
  have h := (vectorOpenNear e l d simple h₀ p₀ near 0 b (actionPolarLe e b)
    (actionPolarDen e b) (by simp [actionPolarDen]) rfl).1
  obtain ⟨z,hz,hp,hy,_⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (near.and (vectorOpenH_ne d simple 0 (algebraMap K ℂ b)))).exists
  refine ⟨l z,hz,?_⟩
  intro he
  obtain ⟨hm,hr⟩ := hp hy
  have he' : l z = l 0 := he.trans (map_zero l).symm
  revert hr hm
  rw [he']
  intro hm hr
  have hh := congrFun (p₀.symm.trans hr) 2
  exact div_ne_zero (by norm_num : (2:ℂ) ≠ 0) hy hh.symm

#print axioms picIdealPoint
end Q484.HeightFull

