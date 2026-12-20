import Q484.HeightFull.ActualOriginCoordinateSupply
import Q484.HeightFull.ActualVectorAtlasGroupOdd
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.Main Q484.Local Q484.Crystal
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option quotPrecheck false
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
local notation "O" => (e ⁻¹ᵁ U K 1)
local notation "N" => ((𝟙 A.variety)⁻¹).left

theorem actualPivotOdd (l : ℂ →+ A.pointsOver ℂ) (surj : Function.Surjective l)
    (L : PeriodPair) (kernel : ∀ z ∈ L.lattice, l z = 0)
    (h₀ : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O)
    (p₀ : pivotRatios e 1 (l 0) h₀ = ![0,1,0])
    {X Y : ℂ → ℂ} (evenX : ∀ z ∉ L.lattice, X (-z) = X z)
    (oddY : ∀ z ∉ L.lattice, Y (-z) = -Y z)
    (coord : ∀ z ∉ L.lattice, ∃ h : (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2,
      pivotRatios e 2 (l z) h = ![X z,Y z / 2,1])
    (y : A.pointsOver ℂ) (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O) :
    ∃ hn : (-y).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O,
      ∀ j : Fin 3, j ≠ 1 → pivotRatios e 1 (-y) hn j = -pivotRatios e 1 y hy j := by
  obtain ⟨z,rfl⟩ := surj y
  by_cases hz : z ∈ L.lattice
  · revert hy
    rw [kernel z hz,neg_zero,← map_zero l]
    intro hy
    refine ⟨hy,?_⟩
    intro j hj
    rw [p₀]
    fin_cases j <;> simp at hj ⊢
  obtain ⟨h,hc⟩ := coord z hz
  obtain ⟨h',hc'⟩ := coord (-z) (by simpa using hz)
  rw [← map_neg]
  have hn : (l (-z)).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O := by
    rw [← vectorPlanePivotMem e _ 2 h' 1,hc',oddY z hz]
    rw [← vectorPlanePivotMem e _ 2 h 1,hc] at hy
    simpa using hy
  refine ⟨hn,?_⟩
  intro j hj
  have mul (x : A.pointsOver ℂ) (hx : x.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
      (hx' : x.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O) :
      pivotRatios e 2 x hx 1 * pivotRatios e 1 x hx' j = pivotRatios e 2 x hx j := by
    unfold pivotRatios
    rw [Q484.AddGraph.chartEval e 2 x.toMul hx,Q484.AddGraph.chartEval e 1 x.toMul hx',Q484.AddGraph.chartEval e 2 x.toMul hx]
    exact (affineCoord_mul (x.toMul.left ≫ e) 2 1 hx hx' j).symm
  apply mul_left_cancel₀ ((vectorPlanePivotMem e _ 2 h' 1).mpr hn)
  rw [mul _ h' hn, mul_neg, hc',evenX z hz,oddY z hz]
  have hm := mul _ h hy
  rw [hc] at hm
  fin_cases j
  · simpa [neg_div] using hm.symm
  · exact False.elim (hj rfl)
  · simpa [neg_div] using hm.symm

#print axioms actualPivotOdd




variable (odd : ∀ (y : A.pointsOver ℂ) (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O),
    ∃ hn : (-y).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O,
      ∀ j : Fin 3, j ≠ 1 → pivotRatios e 1 (-y) hn j = -pivotRatios e 1 y hy j)
include odd
set_option backward.isDefEq.respectTransparency true

theorem actualPolarStable (b : K) :
    N ⁻¹ᵁ (actionPolarOpen e b) = actionPolarOpen e b := by
  have ht (y : A.pointsOver ℂ) (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b) :
      (-y).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b := by
    have h := actionPolarLe e b hy
    obtain ⟨hn,hp⟩ := odd y h
    have d := (vectorOpenBasicEval A O (actionPolarOpen e b) (actionPolarDen e b) rfl y h).mpr hy
    apply (vectorOpenBasicEval A O (actionPolarOpen e b) (actionPolarDen e b) rfl (-y) hn).mp
    rw [actionPolarDen,map_sub,map_one,map_mul,map_pow,AlgHom.commutes,
      vectorOpenPivot e _ y (vectorOpenPoint_fac A _ y h) h] at d
    rw [actionPolarDen,map_sub,map_one,map_mul,map_pow,AlgHom.commutes,
      vectorOpenPivot e _ (-y) (vectorOpenPoint_fac A _ (-y) hn) hn,hp 2 (by decide),neg_sq]
    exact d
  have hh (y : A.pointsOver ℂ) : y.toMul ≫ (𝟙 A.variety)⁻¹ = (-y).toMul := by
    have h := map_neg (restrictPoints A.variety y.toMul) (Additive.ofMul (𝟙 A.variety))
    change Additive.ofMul (y.toMul ≫ (𝟙 A.variety)⁻¹) = Additive.ofMul (y.toMul ≫ 𝟙 A.variety)⁻¹ at h
    rw [Category.comp_id] at h
    exact Additive.ofMul.injective h
  apply le_antisymm
  · apply vectorOpenComplexLE A
    intro y hy
    have hn : (-y).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b := by
      rw [← hh y]
      exact hy
    simpa only [neg_neg] using ht (-y) hn
  · apply vectorOpenComplexLE A
    intro y hy
    have hn := ht y hy
    rw [← hh y] at hn
    exact hn

theorem actualOriginPivotNeg (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (n : (O).toScheme ⟶ (O).toScheme) (hn : n ≫ (O).ι = (O).ι ≫ N) :
    n.appTop (-vectorOpenPivotRatio e 0) = -(-vectorOpenPivotRatio e 0) := by
  let T := vectorOpen A O
  letI : Algebra K Γ((O).toScheme,⊤) := vectorOpenAlgebra T
  haveI := Q484.Projection.abelian_integral A
  haveI : IsAffine T.left := hyperplane_affine e 1
  haveI : Algebra.FiniteType K Γ((O).toScheme,⊤) :=
    ⟨⟨{-(O).topIso.inv (hyperplaneEq e 1 0),-(O).topIso.inv (hyperplaneEq e 1 2)},
      by simp only [Finset.coe_insert,Finset.coe_singleton]; exact vectorOriginTopGen A e he⟩⟩
  apply vectorPlaneSeparate (K := K)
  intro v
  obtain ⟨x,hx⟩ := vectorPlaneEval T v
  let y : A.pointsOver ℂ := Additive.ofMul (x ≫ vectorOpenMap A O)
  have hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O := (x.left (⊥ : PrimeSpectrum ℂ)).property
  obtain ⟨hm,hp⟩ := odd y hy
  have hh : y.toMul ≫ (𝟙 A.variety)⁻¹ = (-y).toMul := by
    have h := map_neg (restrictPoints A.variety y.toMul) (Additive.ofMul (𝟙 A.variety))
    change Additive.ofMul (y.toMul ≫ (𝟙 A.variety)⁻¹) = Additive.ofMul (y.toMul ≫ 𝟙 A.variety)⁻¹ at h
    rw [Category.comp_id] at h
    exact Additive.ofMul.injective h
  have hw : n ≫ ((O).ι ≫ A.variety.hom) = (O).ι ≫ A.variety.hom := by
    rw [← Category.assoc,hn,Category.assoc,Over.w]
  let nn : T ⟶ T := Over.homMk n hw
  have hnx : (x ≫ nn) ≫ vectorOpenMap A O = (-y).toMul := by
    rw [← hh,Category.assoc]
    exact Over.OverMorphism.ext (by change x.left ≫ n ≫ (O).ι = (x.left ≫ (O).ι) ≫ N; rw [hn,Category.assoc])
  rw [map_neg v (-vectorOpenPivotRatio e 0),← hx,← hx,vectorOpenPivot e x y rfl hy]
  change ev (x ≫ nn) (-vectorOpenPivotRatio e 0) = _
  rw [vectorOpenPivot e _ (-y) hnx hm,hp 0 (by decide)]

#print axioms actualPolarStable
#print axioms actualOriginPivotNeg
end Q484.HeightFull

