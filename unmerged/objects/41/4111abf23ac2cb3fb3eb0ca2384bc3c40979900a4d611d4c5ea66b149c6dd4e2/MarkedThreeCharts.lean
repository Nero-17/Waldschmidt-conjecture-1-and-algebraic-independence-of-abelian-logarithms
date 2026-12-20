import Q484.HeightFull.MarkedLocalCharts
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddSection
open Q484.Projection.ProjectiveChart Q484.HeightGrid Filter Topology
open Q484.Local Q484.Main
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 1500000

theorem markedThreeCharts {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (u : ℂ →+ A.pointsOver ℂ)
    {S H X Y ζ : ℂ → ℂ} (d : SlopeDisc S H X Y ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zeroes : ∀ z, S z = 0 ↔ u z = 0)
    (mem : ∀ z, S z ≠ 0 → (u z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (coords : ∀ z (hz : S z ≠ 0), pivotRatios e 2 (u z) (mem z hz) = ![X z,Y z / 2,1])
    (h₀ : (u 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1)
    (p₀ : pivotRatios e 1 (u 0) h₀ = ![0,1,0])
    (near : ∀ᶠ t in 𝓝[≠] (0 : ℂ), Y t ≠ 0 →
      ∃ h : (u t).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
        pivotRatios e 1 (u t) h = ![2 * X t / Y t,1,2 / Y t])
    {T : Over (Spec (.of K))} [GrpObj T] [IsCommMonObj T]
    (π : T ⟶ A.variety) (q : ℂ)
    (sec t w : A.pointsOver ℂ → schemePoints T (Over.mk (fieldSpecMap K ℂ)))
    (U V W : A.variety.left.Opens)
    (a : vectorOpen A U ⟶ T) (b : vectorOpen A V ⟶ T) (c : vectorOpen A W ⟶ T)
    (ha : a ≫ π = vectorOpenMap A U) (hb : b ≫ π = vectorOpenMap A V)
    (hc : c ≫ π = vectorOpenMap A W)
    (hu : ∀ y : A.pointsOver ℂ, y ≠ 0 → y ≠ -u q → y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U)
    (hv : (0 : A.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V)
    (hw : (-u q).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ W)
    (sa : ∀ y : Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen A U,
      sec (Additive.ofMul (y ≫ vectorOpenMap A U)) = Additive.ofMul (y ≫ a))
    (sb : ∀ y : Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen A V,
      t (Additive.ofMul (y ≫ vectorOpenMap A V)) = Additive.ofMul (y ≫ b))
    (sc : ∀ y : Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen A W,
      w (Additive.ofMul (y ≫ vectorOpenMap A W)) = Additive.ofMul (y ≫ c)) :
    let r := fun x z => if u x = 0 then t (u z) else if u x = -u q then w (u z) else sec (u z)
    ∃ (O : ℂ → A.variety.left.Opens) (_ : ∀ x, IsAffineOpen (O x))
      (s : ∀ x, vectorOpen A (O x) ⟶ T),
      (∀ x, s x ≫ π = vectorOpenMap A (O x)) ∧
      ∀ x, ∃ y : ℂ → (Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen A (O x)),
        (∀ f, AnalyticAt ℂ (fun z => ev (y z) f) x) ∧
        ∀ᶠ z in 𝓝 x, y z ≫ vectorOpenMap A (O x) = (u z).toMul ∧
          r x z = Additive.ofMul (y z ≫ s x) := by
  intro r
  have one (x : ℂ) : ∃ (O : A.variety.left.Opens) (s : vectorOpen A O ⟶ T),
      s ≫ π = vectorOpenMap A O ∧ (u x).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O ∧
      ∀ z, ∀ y : Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen A O,
        y ≫ vectorOpenMap A O = (u z).toMul → r x z = Additive.ofMul (y ≫ s) := by
    by_cases h : u x = 0
    · refine ⟨V,b,hb,by rw [h]; exact hv,?_⟩
      intro z y hy
      simpa only [r,if_pos h,hy,Additive.ofMul_toMul] using sb y
    by_cases k : u x = -u q
    · refine ⟨W,c,hc,by rw [k]; exact hw,?_⟩
      intro z y hy
      simpa only [r,if_neg h,if_pos k,hy,Additive.ofMul_toMul] using sc y
    refine ⟨U,a,ha,hu _ h k,?_⟩
    intro z y hy
    simpa only [r,if_neg h,if_neg k,hy,Additive.ofMul_toMul] using sa y
  choose L s hs hL eq using one
  have refineOpen (x : ℂ) : ∃ O : A.variety.left.Opens, IsAffineOpen O ∧ O ≤ L x ∧
      (u x).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O := by
    obtain ⟨B,hB,m,_⟩ := markedAffineStandard e he u x
      (markedPivotAt e u d simple zeroes mem coords h₀ p₀ near x)
    obtain ⟨f,l,mf⟩ := hB.exists_basicOpen_le (V := L x)
      ⟨(u x).toMul.left (⊥ : PrimeSpectrum ℂ),hL x⟩ m.self_of_nhds
    exact ⟨_,hB.basicOpen f,l,mf⟩
  choose O hO le point using refineOpen
  let g := fun x => vectorOpenLE A (le x) ≫ s x
  have fac (x) : vectorOpenLE A (le x) ≫ vectorOpenMap A (L x) = vectorOpenMap A (O x) :=
    Over.OverMorphism.ext (Scheme.homOfLE_ι A.variety.left (le x))
  refine ⟨O,hO,g,fun x => by unfold g; rw [Category.assoc,hs,fac],?_⟩
  refine markedLocalCharts e he u d simple zeroes mem coords h₀ p₀ near O g r point ?_
  intro x z y hy
  have h := eq x z (y ≫ vectorOpenLE A (le x)) (by rw [Category.assoc,fac,hy])
  simpa only [g,Category.assoc] using h
#print axioms markedThreeCharts
end Q484.HeightFull
