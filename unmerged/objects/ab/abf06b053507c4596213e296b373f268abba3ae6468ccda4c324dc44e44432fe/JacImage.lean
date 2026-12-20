import Q484.Unnumbered.JacAll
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
theorem jac_abel_hits [CharZero F] [IsAlgClosed F]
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
    (base : fieldSource F ⟶ C)
    (abel : Function.Surjective (fun D : Fin g → (fieldSource F ⟶ C) =>
      ∑ i, ((Additive.ofMul (D i ≫ f) : (modelBaseObject B₀ F).points) -
             Additive.ofMul (base ≫ f)))) :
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
  apply jac_all_hits B₀ basis p embedding complement main simple gap C f hd
  intro z
  apply subset_closure
  obtain ⟨D,rfl⟩ := abel z
  apply AddSubgroup.sum_mem
  intro i _
  exact AddSubgroup.subset_closure ⟨(D i,base),rfl⟩

#print axioms jac_abel_hits
end Q484.Curve
