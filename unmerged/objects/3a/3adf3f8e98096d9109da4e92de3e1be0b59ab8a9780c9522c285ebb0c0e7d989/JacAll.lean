import Q484.Unnumbered.JacAlgSimple
import Q484.Curve.SectionTwelveRationalMilne
namespace Q484.Curve
open scoped Matrix TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
open Q484.Spread Q484.Local CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
variable {F : Type} [Field F]

attribute [local instance] Lie.localAlgebra sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 9000000 in
attribute [local instance] schemePointZariski pointZariski
set_option maxHeartbeats 9000000 in
theorem jac_all_hits [CharZero F] [IsAlgClosed F]
    [Countable F] [Algebra.IsAlgebraic ℚ F] (B₀ : AbelianVariety ℚ) {g : ℕ}
    (basis : Basis (Fin g) F (lieSpace (modelBaseObject B₀ F).variety (modelBaseObject B₀ F).origin))
    (p : ℕ) [Fact p.Prime] (embedding : F →+* PadicComplex p)
    (complement : ∀ (P X : AbelianVariety F) (i : X.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (Z : AbelianVariety F) (j : X.variety ⟶ Z.variety)
        (r : Z.variety ⟶ X.variety) (q : Z.variety ⟶ P.variety),
          IsMonHom r ∧ IsMonHom q ∧ j ≫ r = 𝟙 _ ∧ j ≫ q = i ∧ Etale q.left)
    (main : allPlacesAbelianLogarithm)
    (simple : modelSimple (modelBaseObject B₀ F) B₀ (modelBaseIso B₀ F))
    [Module.Finite ℤ ↥(fieldEndRing (modelBaseObject B₀ F) F)]
    [Module.Finite ℤ B₀.points]
    (gap : finrank ℤ B₀.points + 2 ≤ g)
    (C : Over (Spec (.of F))) (f : C ⟶ (modelBaseObject B₀ F).variety) [IsClosedImmersion f.left]
    [IsIntegral C.left] [IsProper C.hom] [Smooth C.hom] (hd : topologicalKrullDim C.left = 1)
    (gen : Dense (AddSubgroup.closure (Set.range fun z :
        (fieldSource F ⟶ C) × (fieldSource F ⟶ C) =>
      (Additive.ofMul (z.1 ≫ f) : (modelBaseObject B₀ F).points) - Additive.ofMul (z.2 ≫ f)) :
      Set (modelBaseObject B₀ F).points)) :
    letI := embedding.toAlgebra
    let A := modelBaseObject B₀ F
    let ρ := modelInclusion A B₀ (modelBaseIso B₀ F)
    let H := cpBasisLog A basis p
    let N := A.basisLog basis p (PadicComplex p)
    let V := Submodule.span (PadicComplex p) (Set.range fun y => N (ρ y))
    ∀ x : Over.mk (fieldSpecMap F (PadicComplex p)) ⟶ C, H (Additive.ofMul (x ≫ f)) ∈ V →
      ∃ (B : C.left.Opens) (_ : IsAffineOpen B)
        (y : PadicComplex p → (Over.mk (fieldSpecMap F (PadicComplex p)) ⟶ C))
        (hy : ∀ w, (y w).left (⊥ : PrimeSpectrum (PadicComplex p)) ∈ B),
        y 0 = x ∧
        (∀ a, AnalyticAt (PadicComplex p) (fun w => sectionValue B a (y w).left (hy w)) 0) ∧
        (∃ b : Γ(C.left,B), ∃ c : PadicComplex p,
          (fun w => sectionValue B b (y w).left (hy w)) =ᶠ[𝓝 0] fun w => c + w) ∧
        ∃ d ∈ V, let G := fun w => H (Additive.ofMul (y w ≫ f)) - d
                 AnalyticAt (PadicComplex p) G 0 ∧
                   annihilatorIdeal V (localIntegralTaylor G) =
                     RingHom.ker (PowerSeries.constantCoeff (R := PadicComplex p)) := by
  classical
  letI := embedding.toAlgebra
  intro A ρ H N V x hx
  by_cases alg : ∃ r : fieldSource F ⟶ C, fieldPointArrow F (PadicComplex p) ≫ r = x
  · obtain ⟨r,hr⟩ := alg
    obtain ⟨U,hU,_,y,hy,hy0,ha,b,hb,_,hg,hI⟩ :=
      jac_simple_rational_algebraic B₀ basis p embedding complement main simple gap C f hd r
    have hyx := hy0.trans hr
    refine ⟨U,hU,y,hy,hyx,ha,⟨b,0,by simpa using hb⟩,
      H (Additive.ofMul (y 0 ≫ f)),by rw [hyx]; exact hx,?_⟩
    have hv : N '' (ρ.range : Set A.points) = Set.range (fun y => N (ρ y)) := by
      change N '' (Set.range ρ) = _
      rw [← Set.range_comp]
      rfl
    change annihilatorIdeal (Submodule.span (PadicComplex p) (N '' (ρ.range : Set A.points))) _ = _ at hI
    rw [hv] at hI
    simp only [map_sub] at hg hI
    exact ⟨hg,hI⟩
  · have pos : 0 < finrank F (lieSpace A.variety A.origin) := by
      have h : finrank F (lieSpace A.variety A.origin) = g := by
        simpa using finrank_eq_card_basis basis
      omega
    obtain ⟨U,hU,t,y,hy,hy0,_,ha,ht,hg,hI⟩ :=
      rational_simple_milne_cp p C hd.le x alg B₀ basis complement main pos simple
        (LinearEquiv.refl (PadicComplex p) (Fin g → PadicComplex p)) f hx gap gen
    refine ⟨U,hU,y,hy,hy0,ha,⟨t,_,ht⟩,0,V.zero_mem,?_⟩
    simp only [sub_zero]
    exact ⟨hg, jac_parameter_ideal _ hI⟩
#print axioms jac_all_hits
end Q484.Curve
