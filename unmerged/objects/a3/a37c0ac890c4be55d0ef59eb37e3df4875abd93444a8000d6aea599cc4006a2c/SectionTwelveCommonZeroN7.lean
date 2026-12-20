import Q484.Curve.SectionTwelveLowParameterN7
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
theorem sectionTwelveTranslateIdealN7 {L E : Type*} [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]
    (V : Submodule L E) (f : L → E) (d : E) (hd : d ∈ V) :
    annihilatorIdeal V (localIntegralTaylor (fun z => f z - d)) =
      annihilatorIdeal V (localIntegralTaylor f) := by
  have eq (l : E →ₗ[L] L) (hl : V ≤ LinearMap.ker l) (i : ℕ) :
      l (localIntegralTaylor (fun z => f z - d) i) = l (localIntegralTaylor f i) := by
    cases i with
    | zero =>
      rw [localIntegralTaylor_zero, localIntegralTaylor_zero, map_sub,
        LinearMap.mem_ker.mp (hl hd), sub_zero]
    | succ i =>
      have dh : deriv (fun z => f z - d) = deriv f := by
        funext z
        exact deriv_sub_const d
      simp only [localIntegralTaylor, iteratedDeriv_succ', dh]
  unfold annihilatorIdeal
  congr 1
  ext h
  constructor
  · rintro ⟨l,hl,hc⟩
    exact ⟨l,hl,fun i => (hc i).trans (eq l hl i)⟩
  · rintro ⟨l,hl,hc⟩
    exact ⟨l,hl,fun i => (hc i).trans (eq l hl i).symm⟩

set_option maxHeartbeats 9000000 in
theorem sectionTwelveCommonZeroN7 [CharZero F] [IsAlgClosed F]
    {I : Type} [Fintype I] (e : I → ℕ) [Countable F] [Algebra.IsAlgebraic ℚ F]
    (B₀ : AbelianVariety ℚ) (Bfac : I → AbelianVariety ℚ) {g : ℕ}
    (basis : Basis (Fin g) F (lieSpace (modelBaseObject B₀ F).variety (modelBaseObject B₀ F).origin))
    (p : ℕ) [Fact p.Prime] (embedding : F →+* PadicComplex p)
    (orth : ∀ i j, i ≠ j → ∀ g : (Bfac i).variety ⟶ (Bfac j).variety, ∀ [IsMonHom g], g = 1)
    (complement : ∀ (P X : AbelianVariety F) (i : X.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (Z : AbelianVariety F) (j : X.variety ⟶ Z.variety)
        (r : Z.variety ⟶ X.variety) (q : Z.variety ⟶ P.variety),
          IsMonHom r ∧ IsMonHom q ∧ j ≫ r = 𝟙 _ ∧ j ≫ q = i ∧ Etale q.left)
    (main : allPlacesAbelianLogarithm)
    (positive : ∀ i, 0 < Module.finrank F (lieSpace (modelBaseObject (Bfac i) F).variety (modelBaseObject (Bfac i) F).origin))
    (simple : ∀ i, modelSimple (modelBaseObject (Bfac i) F) (Bfac i) (modelBaseIso (Bfac i) F))
    -- Milne, Abelian Varieties, Theorem 12.5 applied to End over F.
    [∀ i, Module.Finite ℤ ↥(fieldEndRing (modelBaseObject (Bfac i) F) F)]
    [∀ i, Module.Finite ℤ (Bfac i).points]
    (P : AbelianVariety ℚ) (ρ : ∀ j : Σ i, Fin (e i), P.variety ⟶ (Bfac j.1).variety)
    [∀ j, IsMonHom (ρ j)]
    (h : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (Bfac j.1).variety) P.variety ρ))
    (φ : B₀.variety ⟶ P.variety) [IsMonHom φ] [IsFinite φ.left] [Surjective φ.left] [Etale φ.left]
    (low : ∀ i, finrank ℤ (Bfac i).points <
      finrank F (lieSpace (modelBaseObject (Bfac i) F).variety (modelBaseObject (Bfac i) F).origin))
    (C : Over (Spec (.of F))) (f : C ⟶ (modelBaseObject B₀ F).variety) [IsClosedImmersion f.left]
    [IsIntegral C.left] [IsProper C.hom] [Smooth C.hom] (hd : topologicalKrullDim C.left = 1)
    (x : fieldSource F ⟶ C) :
    letI := embedding.toAlgebra
    let A := modelBaseObject B₀ F
    let Γ := (modelInclusion A B₀ (modelBaseIso B₀ F)).range
    let H := cpBasisLog A basis p
    let N := A.basisLog basis p (PadicComplex p)
    H (Additive.ofMul ((fieldPointArrow F (PadicComplex p) ≫ x) ≫ f)) ∈
      Submodule.span (PadicComplex p) (N '' (Γ : Set A.points)) →
      ∃ (B : C.left.Opens) (_ : IsAffineOpen B) (hx : pointSupport C x ∈ B)
        (y : PadicComplex p → (Over.mk (fieldSpecMap F (PadicComplex p)) ⟶ C))
        (hy : ∀ w, (y w).left (⊥ : PrimeSpectrum (PadicComplex p)) ∈ B),
        y 0 = fieldPointArrow F (PadicComplex p) ≫ x ∧
        (∀ a, AnalyticAt (PadicComplex p) (fun w => sectionValue B a (y w).left (hy w)) 0) ∧
        ∃ b : Γ(C.left,B), ((fun w => sectionValue B b (y w).left (hy w)) =ᶠ[𝓝 0] fun w => w) ∧
        Irreducible (C.left.presheaf.germ B (pointSupport C x) hx b) ∧
        let v : PadicComplex p → A.trivialExtension.ambientPoints (PadicComplex p) :=
          fun w => Additive.ofMul (y w ≫ f)
        let g := fun w => H (v w)
        AnalyticAt (PadicComplex p) g 0 ∧
        annihilatorIdeal (Submodule.span (PadicComplex p) (N '' (Γ : Set A.points)))
          (localIntegralTaylor g) = RingHom.ker (PowerSeries.constantCoeff (R := PadicComplex p)) := by
  classical
  letI := embedding.toAlgebra
  intro A Γ H N hx
  obtain ⟨B,hB,hxB,y,hy,h0,ha,b,hb,irr,hg,hI⟩ :=
    sectionTwelveLowParameterN7 e B₀ Bfac basis p embedding orth complement main positive
      simple P ρ h φ low C f hd x
  refine ⟨B,hB,hxB,y,hy,h0,ha,b,hb,irr,?_⟩
  let u := fun w => H (Additive.ofMul (y w ≫ f))
  let V := Submodule.span (PadicComplex p) (N '' (Γ : Set A.points))
  have hv : u 0 ∈ V := by dsimp [u]; rw [h0]; exact hx
  simp only [map_sub] at hg hI
  change AnalyticAt (PadicComplex p) (fun w => u w - u 0) 0 at hg
  change annihilatorIdeal V (localIntegralTaylor (fun w => u w - u 0)) = _ at hI
  rw [sectionTwelveTranslateIdealN7 V u (u 0) hv] at hI
  refine ⟨?_,hI⟩
  have h := hg.add (analyticAt_const (v := u 0))
  change AnalyticAt (PadicComplex p) (fun w => (u w - u 0) + u 0) 0 at h
  simpa only [sub_add_cancel] using h

#print axioms sectionTwelveCommonZeroN7
end Q484.Curve
