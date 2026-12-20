import Q484.Curve.SectionTwelveOne
import Q484.Curve.SigmaRankSaturation

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank TopologicalSpace Module MvPolynomial
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [Algebra k K] [IsAlgClosed K] {n : ℕ}

noncomputable def sectionTwelveOneImage (A Y : AbelianVariety k)
    (π : A.variety ⟶ Y.variety) [IsMonHom π] (Γ : AddSubgroup A.points)
    (L : A.points →+ (Fin n → K)) : AddSubgroup Y.points :=
  (((Submodule.span K (L '' (Γ : Set A.points))).toAddSubgroup).comap L).map (mapPoints A Y π)

/-- Theorem 12.1 with both ranks computed by tensoring the actual groups with ℚ.
The finite generation of scheme homomorphisms is Milne, Abelian Varieties, Thm. 12.5. -/
theorem sectionTwelveOneIntegral (main : allPlacesAbelianLogarithm)
    (A : AbelianVariety k) (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    (Γ : AddSubgroup A.points) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hd : Dense {z : K | IsAlgebraic ℚ_[p] z})
    (L : A.points →+ (Fin n → K)) (hn : A.normalizedLog p chart L)
    (complement : ∀ (P X : AbelianVariety k) (i : X.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (Z : AbelianVariety k) (j : X.variety ⟶ Z.variety)
        (r : Z.variety ⟶ X.variety) (q : Z.variety ⟶ P.variety),
          IsMonHom r ∧ IsMonHom q ∧ j ≫ r = 𝟙 _ ∧ j ≫ q = i ∧ Etale q.left)
    (milne : ∀ B Y : AbelianVariety k, Module.Finite ℤ (sectionTwelveOneHom B Y)) :
    ∃ (r : ℕ) (g : Fin r → A.points) (F : FamilyGeometry A g),
      Set.range g ⊆ Γ ∧ LinearIndependent K (L ∘ g) ∧
      Submodule.span K (L '' Set.range g) = Submodule.span K (L '' (Γ : Set A.points)) ∧
      ∃ V : Submodule k (Fin n → k),
      (∀ v, v ∈ V ↔ ∀ y : Fin F.d → k, finrank k (columnsAt (stollMatrix chart F) y) = r →
        v ∈ columnsAt (stollMatrix chart F) y) ∧
      (∀ (q : ℕ) [Fact q.Prime] (T : Type) [NontriviallyNormedField T] [CharZero T]
        [CompleteSpace T] [IsAlgClosed T] [Algebra k T] [NormedAlgebra ℚ_[q] T],
        Dense {z : T | IsAlgebraic ℚ_[q] z} →
        ∀ N : A.points →+ (Fin n → T), A.normalizedLog q chart N →
        LinearIndependent T (N ∘ g) ∧
        Submodule.span T (N '' Set.range g) = Submodule.span T (N '' (Γ : Set A.points)) ∧
        logPreimage Γ L K = logPreimage Γ N T ∧
        ∀ v : Fin n → k, v ∈ V ↔ algebraMap k T ∘ v ∈ Submodule.span T (N '' (Γ : Set A.points))) ∧
      ∃ (H : StollSubgroups A → AbelianVariety k)
        (inc : ∀ i, (H i).variety ⟶ A.variety) (mon : ∀ i, IsMonHom (inc i)),
      letI := mon
      (∀ i, IsClosedImmersion (inc i).left) ∧ (∀ i, subgroupPoints (H i) A (inc i) = i.val) ∧
      ∃ j : StollSubgroups A,
        subgroupLie (H j) A (inc j) chart ≤ V ∧
        (∀ i, subgroupLie (H i) A (inc i) chart ≤ V →
          subgroupPoints (H i) A (inc i) ≤ subgroupPoints (H j) A (inc j)) ∧
        (subgroupPoints (H j) A (inc j) : Set A.points) ⊆ logPreimage Γ L K ∧
        ∀ (Y : AbelianVariety k) (π : A.variety ⟶ Y.variety) [IsMonHom π] [Surjective π.left],
          IsPullback (inc j).left (H j).variety.hom π.left Y.origin.left →
          FiniteDimensional ℚ (TensorProduct ℤ ℚ (sectionTwelveOneImage A Y π Γ L)) ∧
          finrank ℚ (TensorProduct ℤ ℚ (sectionTwelveOneImage A Y π Γ L)) ≤
            finrank ℚ (TensorProduct ℤ ℚ (sectionTwelveOneHom F.B Y)) := by
  letI := milne
  obtain ⟨r,g,F,hg,hi,hs,V,desc,places,H,inc,mon,closed,rep,j,inside,largest,contained,rank⟩ :=
    sectionTwelveOne main A chart good Γ p hd L hn (complement := complement)
      (fun B Y => (sectionTwelveOneHomBound B Y).1)
  letI := mon
  refine ⟨r,g,F,hg,hi,hs,V,desc,places,H,inc,mon,closed,rep,j,inside,largest,contained,?_⟩
  intro Y π mπ sur pb
  obtain ⟨_,fd,bound⟩ := rank Y π pb
  let S := sectionTwelveOneImage A Y π Γ L
  have eq : (S.subtype.range : Set Y.points) = mapPoints A Y π '' logPreimage Γ L K := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact z.property
    · intro hy
      exact ⟨⟨y,hy⟩,rfl⟩
  have inj : Function.Injective S.subtype := fun _ _ h => Subtype.ext h
  have re := rationalInclusionRank S.subtype inj
  rw [eq] at re
  refine ⟨?_,re.symm.le.trans (bound.trans (sectionTwelveOneHomBound F.B Y).2)⟩
  let U := Submodule.span ℚ (rationalTensor Y.points '' (mapPoints A Y π '' logPreimage Γ L K))
  letI : FiniteDimensional ℚ U := fd
  let t := rationalLift ((rationalTensor Y.points).comp S.subtype)
  have sub : LinearMap.range t ≤ U := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨a,ha,z,hz⟩ := rationalTensor_denominator x
    have hm : t (rationalTensor S z) ∈ U := by
      rw [show t (rationalTensor S z) = rationalTensor Y.points z.val from rationalLift_apply _ z]
      exact Submodule.subset_span ⟨z.val,z.property,rfl⟩
    rw [← hz,map_zsmul,← Int.cast_smul_eq_zsmul ℚ] at hm
    simpa only [inv_smul_smul₀ (Int.cast_ne_zero.mpr ha : (a : ℚ) ≠ 0)] using
      U.smul_mem (a : ℚ)⁻¹ hm
  let u := t.codRestrict U (fun x => sub ⟨x,rfl⟩)
  exact FiniteDimensional.of_injective u (fun _ _ h =>
    rationalLift_injective S.subtype inj (congrArg Subtype.val h))

end Q484.Curve
