import FiniteRankActual
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank TopologicalSpace Module MvPolynomial
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [Algebra k K] [IsAlgClosed K] {n : ℕ}

open Q484.Main Q484.Spectral Q484.Tensor Q484.OneEquation

theorem third41ImageEveryPlace (refs : ClassicalReferences)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25)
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
        (∀ (q : ℕ) [Fact q.Prime] (T : Type) [NontriviallyNormedField T] [CharZero T]
          [CompleteSpace T] [IsAlgClosed T] [Algebra k T] [NormedAlgebra ℚ_[q] T],
          Dense {z : T | IsAlgebraic ℚ_[q] z} →
          ∀ N : A.points →+ (Fin n → T), A.normalizedLog q chart N →
            (j.val : Set A.points) ⊆ logPreimage Γ N T ∧
            ∀ (Y : AbelianVariety k) (π : A.variety ⟶ Y.variety) [IsMonHom π] [Surjective π.left],
              IsPullback (inc j).left (H j).variety.hom π.left Y.origin.left →
              sectionTwelveOneImage A Y π Γ L = sectionTwelveOneImage A Y π Γ N ∧
              FiniteDimensional ℚ (TensorProduct ℤ ℚ (sectionTwelveOneImage A Y π Γ N)) ∧
              finrank ℚ (TensorProduct ℤ ℚ (sectionTwelveOneImage A Y π Γ N)) ≤
                finrank ℚ (TensorProduct ℤ ℚ (sectionTwelveOneHom F.B Y))) := by
  obtain ⟨r,g,F,hg,hi,hs,V,desc,places,H,inc,mon,closed,rep,j,inside,largest,contained,hall,rank⟩ :=
    finiteRankActual refs extension comparison boundary plane A chart good Γ p hd L hn complement milne
  letI := mon
  refine ⟨r,g,F,hg,hi,hs,V,desc,places,H,inc,mon,closed,rep,j,inside,largest,contained,?_⟩
  intro q _ T _ _ _ _ _ _ dense N norm
  constructor
  · simpa only [rep j] using hall q T dense N norm
  intro Y π _ _ pb
  have hpre := (places q T dense N norm).2.2.1
  have hbase : ((Submodule.span K (L '' (Γ : Set A.points))).toAddSubgroup).comap L =
      ((Submodule.span T (N '' (Γ : Set A.points))).toAddSubgroup).comap N := by
    ext x
    exact Set.ext_iff.mp hpre x
  have himage : sectionTwelveOneImage A Y π Γ L = sectionTwelveOneImage A Y π Γ N := by
    unfold sectionTwelveOneImage
    rw [hbase]
  refine ⟨himage, ?_⟩
  rw [← himage]
  exact rank Y π pb

end Q484.Curve
