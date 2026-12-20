import Q484.Curve.SectionTwelveDegreeGGK
import Q484.Curve.SectionTwelvePullEmbedding
import Q484.Curve.SectionTwelveOne
import Q484.Curve.SectionTwelveTwo
import Q484.Curve.SectionTwelveOneHom

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank TopologicalSpace Module MvPolynomial
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski Lie.localAlgebra
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [Algebra k K] [IsAlgClosed K] {n : ℕ}

variable (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)

/-- §12.2 with one maximal tuple and subgroup, all places, and every
prescribed quotient and very ample embedding. The local pullbacks of the
coordinate sections use the same rational frame as the counting bound.
Bézout and Bertini are only needed on the chosen image curve. -/
theorem sectionTwelvePolarized (main : allPlacesAbelianLogarithm)
    (A : AbelianVariety k) (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    (Γ : AddSubgroup A.points) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hd : Dense {z : K | IsAlgebraic ℚ_[p] z})
    (L : A.points →+ (Fin n → K)) (hn : A.normalizedLog p chart L)
    (complement : ∀ (P X : AbelianVariety k) (i : X.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (Z : AbelianVariety k) (j : X.variety ⟶ Z.variety)
        (r : Z.variety ⟶ X.variety) (q : Z.variety ⟶ P.variety),
          IsMonHom r ∧ IsMonHom q ∧ j ≫ r = 𝟙 _ ∧ j ≫ q = i ∧ Etale q.left)
    (milne : ∀ B Y : AbelianVariety k, Module.Finite ℤ (sectionTwelveOneHom B Y))
    {ample : ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F]
      (P : AbelianVariety F), (Set P.points → ℕ) → Prop}
    {c : ℕ → ℕ → ℝ} (ggk : GGKUniform ample c)
    (f : C ⟶ A.variety)
    (hxC : topologicalKrullDim C.left ≤ 1)
    (gen : ∀ (Z : Over (Spec (.of k))) [GrpObj Z] [IsCommMonObj Z]
      (i : Z ⟶ A.variety) [IsMonHom i] [IsClosedImmersion i.left],
      (∀ x y, ∃ z : fieldSource k ⟶ Z, z ≫ i =
        (stollCurvePoints C A f x - stollCurvePoints C A f y).toMul) → Surjective i.left)
    [Algebra k C.left.functionField]
    [∀ x : Pts, IsDiscreteValuationRing (stollStalk C x)]

    [∀ x : Pts, IsScalarTower k (stollStalk C x) C.left.functionField]
    (uniformizer : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (uniformizer x))

    (emptySection : ∃ D, stollSections C uniformizer irr D = ⊥)
    (existsSection : ∃ bound : ℤ, ∀ D, bound ≤ stollDegree D → stollSections C uniformizer irr D ≠ ⊥)
    :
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
        commonZeros Γ (stollCurvePoints C A f) L K = commonZeros Γ (stollCurvePoints C A f) N T ∧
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
        ∀ (Y : AbelianVariety k) (π : A.variety ⟶ Y.variety) [IsMonHom π] [LocallyOfFiniteType π.left] [Surjective π.left],
          IsPullback (inc j).left (H j).variety.hom π.left Y.origin.left →
          2 ≤ n - finrank k (subgroupLie (H j) A (inc j) chart) →
          ∀ (J : Type) [Fintype J] (v : Y.points → J → k), stollProjectiveEmbedding Y v →
          ∀ deg : Set Y.points → ℕ, ample k Y deg →
          ∀ lengths : ((J → k) →ₗ[k] k) → Y.points →₀ ℕ,
          (let Z := Set.range (mapPoints A Y π ∘ stollCurvePoints C A f);
           ∀ l : (J → k) →ₗ[k] k, (∃ y ∈ Z, l (v y) ≠ 0) →
            (∀ y, lengths l y ≠ 0 ↔ y ∈ Z ∧ l (v y) = 0) ∧
            ∑ y ∈ (lengths l).support, lengths l y = deg Z) →
          (∃ l : (J → k) →ₗ[k] k,
            (∃ y ∈ Set.range (mapPoints A Y π ∘ stollCurvePoints C A f), l (v y) ≠ 0) ∧
            ∀ y, lengths l y ≤ 1) →
    ∃ w : J → C.left.functionField, (∀ x a, v (mapPoints A Y π (stollCurvePoints C A f x)) a ≠ 0 →
      w a ≠ 0 ∧ ∀ b, ∃ u : stollStalk C x,
        algebraMap (stollStalk C x) C.left.functionField u = w b / w a ∧
        stollResidue C x u = v (mapPoints A Y π (stollCurvePoints C A f x)) b /
          v (mapPoints A Y π (stollCurvePoints C A f x)) a) ∧
    ∃ R : Pts →₀ ℤ, (∀ x, ∃ i, v (mapPoints A Y π (stollCurvePoints C A f x)) i ≠ 0 ∧
      ∃ h : w i ≠ 0, R x = stollPrincipal C hxC uniformizer irr (Units.mk0 (w i) h)⁻¹ x) ∧
    (∃ (U : J → Y.variety.left.Opens) (sections : ∀ i, J → Γ(Y.variety.left,U i)),
      (⨆ i, U i) = ⊤ ∧
      (∀ (y : Y.points) i, pointSupport Y.variety y.toMul ∈ U i ↔ v y i ≠ 0) ∧
      (∀ (y : Y.points) i (h : pointSupport Y.variety y.toMul ∈ U i) a,
        sectionValue (U i) (sections i a) y.toMul.left h = v y a / v y i) ∧
      (∃ a x, v (stollCurvePoints C Y (f ≫ π) x) a ≠ 0) ∧
      ∀ a, (∃ x, v (stollCurvePoints C Y (f ≫ π) x) a ≠ 0) →
    ∃ E : Pts →₀ ℤ, stollDegree E = stollDegree R ∧
      ∀ (x : Pts) (i : J) (h : pointSupport C x ∈ (f ≫ π).left ⁻¹ᵁ U i),
        ∃ (n : ℕ) (u : (stollStalk C x)ˣ), E x = n ∧
          C.left.presheaf.germ ((f ≫ π).left ⁻¹ᵁ U i) _ h
            ((f ≫ π).left.appLE (U i) _ le_rfl (sections i a)) = u.val * uniformizer x ^ n) ∧
    deg (Set.range (mapPoints A Y π ∘ stollCurvePoints C A f)) ≤ (stollDegree R).toNat ∧
    (commonZeros Γ (stollCurvePoints C A f) L K).Finite ∧
    ((commonZeros Γ (stollCurvePoints C A f) L K).ncard : ℝ) ≤
      (stollDegree R).toNat *
      (max 1 (c (n - finrank k (subgroupLie (H j) A (inc j) chart))
        (deg (Set.range (mapPoints A Y π ∘ stollCurvePoints C A f))))) ^
          (1 + finrank ℚ (TensorProduct ℤ ℚ (sectionTwelveOneHom F.B Y))) := by
  letI := milne
  have finite (B Y : AbelianVariety k) := (sectionTwelveOneHomBound B Y).1
  obtain ⟨r,g,F,hg,hi,hs,V,hV,places,H,inc,mon,closed,rep,j,inside,largest,sub,rank⟩ :=
    sectionTwelveOne main A chart good Γ p hd L hn complement finite
  letI := mon
  letI := closed
  refine ⟨r,g,F,hg,hi,hs,V,hV,?_,H,inc,mon,closed,rep,j,inside,largest,sub,?_⟩
  · intro q _ T _ _ _ _ _ _ ht N hN
    obtain ⟨_,_,pre,alg⟩ := places q T ht N hN
    refine ⟨?_,alg⟩
    rw [commonZeros_eq,commonZeros_eq,pre]
  intro Y π mπ ft sur pb threshold J fin v emb deg pol lengths bezout bertini
  obtain ⟨w,ratios,R,frame,degree,hfin,bound⟩ :=
    sectionTwelveDegreeGGK C ggk p A Y f π hxC (H j) F.B (inc j) pb chart good threshold
      gen Γ L (rank Y π pb).2 uniformizer irr emptySection existsSection v emb deg pol lengths bezout bertini
  have pull := sectionTwelvePullEmbedding C hxC uniformizer irr A Y f π
    emptySection existsSection v w ratios R frame emb
  refine ⟨w,ratios,R,frame,pull,degree,hfin,bound.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_max_left _ _) (Nat.add_le_add_left (sectionTwelveOneHomBound F.B Y).2 1))
    (Nat.cast_nonneg _)

end Q484.Curve



