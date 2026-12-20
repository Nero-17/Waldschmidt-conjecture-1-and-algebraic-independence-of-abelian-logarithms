import Q484.Unnumbered.JacAlg
import Q484.Curve.StollImmersedSimple
import Q484.Curve.SectionTwelveHighMilne
import Q484.Curve.StollFirstOrder
namespace Q484.Curve
open scoped Matrix TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
open Q484.Spread Q484.Local CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
variable {F : Type} [Field F]

attribute [local instance] Lie.localAlgebra sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 9000000 in
theorem jac_simple_rational_algebraic [CharZero F] [IsAlgClosed F]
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
    (x : fieldSource F ⟶ C) :
    letI := embedding.toAlgebra
    let A := modelBaseObject B₀ F
    let Γ := (modelInclusion A B₀ (modelBaseIso B₀ F)).range
    let H := cpBasisLog A basis p
    let N := A.basisLog basis p (PadicComplex p)
      ∃ (B : C.left.Opens) (_ : IsAffineOpen B) (hx : pointSupport C x ∈ B)
        (y : PadicComplex p → (Over.mk (fieldSpecMap F (PadicComplex p)) ⟶ C))
        (hy : ∀ w, (y w).left (⊥ : PrimeSpectrum (PadicComplex p)) ∈ B),
        y 0 = fieldPointArrow F (PadicComplex p) ≫ x ∧
        (∀ a, AnalyticAt (PadicComplex p) (fun w => sectionValue B a (y w).left (hy w)) 0) ∧
        ∃ b : Γ(C.left,B), ((fun w => sectionValue B b (y w).left (hy w)) =ᶠ[𝓝 0] fun w => w) ∧
        Irreducible (C.left.presheaf.germ B (pointSupport C x) hx b) ∧
        let v : PadicComplex p → A.trivialExtension.ambientPoints (PadicComplex p) :=
          fun w => Additive.ofMul (y w ≫ f)
        let g := fun w => H (v w - v 0)
        AnalyticAt (PadicComplex p) g 0 ∧
        annihilatorIdeal (Submodule.span (PadicComplex p) (N '' (Γ : Set A.points)))
          (localIntegralTaylor g) = RingHom.ker (PowerSeries.constantCoeff (R := PadicComplex p)) := by
  classical
  letI := embedding.toAlgebra
  let A := modelBaseObject B₀ F
  let A := modelBaseObject B₀ F
  have dim : finrank F (lieSpace A.variety A.origin) = g := by
    simpa using finrank_eq_card_basis basis
  let e : Unit → ℕ := fun _ => 1
  let ρ : ∀ _ : Σ i, Fin (e i), B₀.variety ⟶ B₀.variety := fun _ => 𝟙 _
  have lim : IsLimit (Fan.mk (f := fun _ : Σ i, Fin (e i) => B₀.variety) B₀.variety ρ) := by
    let j : Σ i, Fin (e i) := ⟨(),⟨0,by decide⟩⟩
    refine Fan.IsLimit.mk _ (fun s => s.proj j) ?_ ?_
    · intro s i
      have eq : i = j := by
        obtain ⟨⟨⟩,i⟩ := i
        have hi : i = (⟨0,by decide⟩ : Fin 1) := Subsingleton.elim _ _
        subst i
        rfl
      subst i
      simp [ρ]
    · intro s m hm
      simpa [ρ] using hm j
  letI := embedding.toAlgebra
  obtain ⟨_,_,_,_,_,_,_,_,bot,_⟩ := sectionTwelveHighMilne e B₀ (fun _ => B₀) basis p embedding
    (fun i j ne => (ne (Subsingleton.elim i j)).elim) complement main
    (fun _ => by change 0 < finrank F (lieSpace A.variety A.origin); omega)
    (fun _ => simple) B₀ ρ lim (𝟙 _)
  exact jac_algebraic_analytic C hd A f basis (modelInclusion A B₀ (modelBaseIso B₀ F)).range p
    (bot (fun _ => by change finrank ℤ B₀.points < finrank F (lieSpace A.variety A.origin); omega)) x
end Q484.Curve
