import Q484.Curve.StollOriginalOrdersN7
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module MvPolynomial
open scoped Classical CategoryTheory.MonObj
attribute [local instance] Lie.localAlgebra
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

variable {(PadicComplex p) : Type} [Field (PadicComplex p)] [CharZero (PadicComplex p)] [IsAlgClosed (PadicComplex p)] [Algebra.IsAlgebraic ℚ (PadicComplex p)]
    {n : ℕ} (C : Over (Spec (.of (PadicComplex p)))) [IsIntegral C.left] [IsProper C.hom] [Smooth C.hom]
local notation "Pts" => (fieldSource (PadicComplex p) ⟶ C)

attribute [local instance] VectorExtension.ambientTopology schemePointZariski pointZariski sectionAlgebra
open Filter Topology Polynomial
theorem stoll_original_orders_cp_actual (main : allPlacesAbelianLogarithm)
    (A : AbelianVariety (PadicComplex p)) (f : C ⟶ A.variety) (hd : topologicalKrullDim C.left = 1)
    (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    (Γ : AddSubgroup A.points) (p : ℕ) [Fact p.Prime] [Algebra (PadicComplex p) (PadicComplex p)]
    (L : A.points →+ (Fin n → (PadicComplex p))) (hn : A.normalizedLog p chart L)
    (rank : finrank (PadicComplex p) (Submodule.span (PadicComplex p) (L '' (Γ : Set A.points))) < n)
    (ha : IsAffineOpen chart.U)
    (gen : Dense (AddSubgroup.closure (Set.range fun z : Pts × Pts =>
      (Additive.ofMul (z.1 ≫ f) : A.points) - Additive.ofMul (z.2 ≫ f)) : Set A.points))
    (rr :
    letI := stollFieldAlgebra C
    letI : ∀ x : Pts, IsDiscreteValuationRing (stollStalk C x) := stollSmoothDVR C hd
    letI : ∀ x : Pts, IsScalarTower (PadicComplex p) (stollStalk C x) C.left.functionField := stollFieldTower C
    ∀ (π : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (π x)) (δ : Derivation (PadicComplex p) C.left.functionField C.left.functionField), δ ≠ 0 →
      ∀ (a : Pts → C.left.functionFieldˣ) (R : Pts →₀ ℤ),
      (∀ x, (a x).val = (δ (algebraMap (stollStalk C x) C.left.functionField (π x)))⁻¹) →
      (∀ x, stollPrincipal C hd.le π irr (a x) x = R x) →
      ∀ d, (finrank (PadicComplex p) (stollSections C π irr d) : ℤ) - finrank (PadicComplex p) (stollSections C π irr (R-d)) =
        stollDegree d + 1 - finrank (PadicComplex p) (stollSections C π irr R)) :
    letI := stollFieldAlgebra C
    letI : ∀ x : Pts, IsDiscreteValuationRing (stollStalk C x) := stollSmoothDVR C hd
    letI : ∀ x : Pts, IsScalarTower (PadicComplex p) (stollStalk C x) C.left.functionField := stollFieldTower C
    ∃ (π : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (π x)),
    ∃ (U : C.left.Opens) (_ : Nonempty U) (_ : IsAffineOpen U) (t : Γ(C.left,U))
      (δ : Derivation (PadicComplex p) C.left.functionField C.left.functionField) (z : Fin n → C.left.functionField),
    (δ (C.left.germToFunctionField U t) = 1) ∧
    (letI : Algebra Γ(C.left,U) C.left.functionField := (C.left.germToFunctionField U).hom.toAlgebra
     IsMapDifferential C U t A chart f (diagonalForms (F := (PadicComplex p)) (C.left.germToFunctionField U t) z)) ∧
    ∃ expand : ∀ x : Pts, stollStalk C x →ₐ[(PadicComplex p)] PowerSeries (PadicComplex p), (∀ x, expand x (π x) = PowerSeries.X) ∧
    ∃ (a : Pts → C.left.functionFieldˣ) (R : Pts →₀ ℤ),
    (∀ x, (a x).val = (δ (algebraMap (stollStalk C x) C.left.functionField (π x)))⁻¹) ∧
    (∀ x, stollPrincipal C hd.le π irr (a x) x = R x) ∧
    ∃ hz : ∀ i, z i ∈ stollSections C π irr R,
    let φ := stollDiagonalPull (stollSections C π irr R) z hz
    ∃ germ : ∀ x : Pts, (stollSections C π irr R) →ₗ[(PadicComplex p)] stollStalk C x,
    (∀ x w, algebraMap (stollStalk C x) C.left.functionField (germ x w) = (a x).val * w.val) ∧
    ∃ D : Pts → ℕ, {x | D x ≠ 0}.Finite ∧
      (∀ x, (∀ l, π x ^ D x ∣ germ x (stollQuotientPull (stollFixed A Γ L) φ l)) ∧
        ∃ l, ¬ π x ^ (D x + 1) ∣ germ x (stollQuotientPull (stollFixed A Γ L) φ l)) ∧
      (∃ S : Finset (commonZeros Γ (stollCurvePoints C A f) L (PadicComplex p)),
        (∀ x, x ∈ S ↔ D x.val ≠ 0) ∧
        (∑ x ∈ S, (D x.val + 1 - 1)) ≤
          2 * finrank (PadicComplex p) (stollSections C π irr R) - 2 * (n - finrank (PadicComplex p) (stollFixed A Γ L))) ∧
      (∑' x : commonZeros Γ (stollCurvePoints C A f) L (PadicComplex p), D x.val) ≤
        2 * finrank (PadicComplex p) (stollSections C π irr R) - 2 * (n - finrank (PadicComplex p) (stollFixed A Γ L)) ∧
      ∀ (q : ℕ) [Fact q.Prime] [Algebra (PadicComplex p) (PadicComplex q)],
      ∃ H : A.trivialExtension.ambientPoints (PadicComplex q) →+ (Fin n → PadicComplex q),
      let N : A.points →+ (Fin n → PadicComplex q) :=
        H.comp (restrictPoints A.variety (fieldPointArrow (PadicComplex p) (PadicComplex q)))
      @Continuous _ _ (A.trivialExtension.ambientTopology (L := PadicComplex q)) _ H ∧ AmbientLogGerm A.trivialExtension chart H ∧ A.normalizedLog q chart N ∧
      commonZeros Γ (stollCurvePoints C A f) L (PadicComplex p) =
        commonZeros Γ (stollCurvePoints C A f) N (PadicComplex q) ∧
      ∀ x ∈ commonZeros Γ (stollCurvePoints C A f) N (PadicComplex q),
      ∃ (B : C.left.Opens) (_ : IsAffineOpen B) (hx : pointSupport C x ∈ B)
        (y : PadicComplex q → (Over.mk (fieldSpecMap (PadicComplex p) (PadicComplex q)) ⟶ C))
        (hy : ∀ w, (y w).left (⊥ : PrimeSpectrum (PadicComplex q)) ∈ B),
        y 0 = fieldPointArrow (PadicComplex p) (PadicComplex q) ≫ x ∧
        (∀ a, AnalyticAt (PadicComplex q) (fun w => sectionValue B a (y w).left (hy w)) 0) ∧
        ∃ b : Γ(C.left,B), ((fun w => sectionValue B b (y w).left (hy w)) =ᶠ[𝓝 0] fun w => w) ∧
        C.left.presheaf.germ B (pointSupport C x) hx b = π x ∧
        let v : PadicComplex q → A.trivialExtension.ambientPoints (PadicComplex q) :=
          fun w => Additive.ofMul (y w ≫ f)
        let g := fun w => H (v w)
        AnalyticAt (PadicComplex q) g 0 ∧
        ExactSeriesOrder (annihilatorIdeal (Submodule.span (PadicComplex q) (N '' (Γ : Set A.points)))
          (localIntegralTaylor g)) (D x + 1) ∧
        (finrank (PadicComplex p) (stollSections C π irr R) = n → stollFixed A Γ L = ⊥ →
          ExactSeriesOrder (annihilatorIdeal (Submodule.span (PadicComplex q) (N '' (Γ : Set A.points)))
            (localIntegralTaylor g)) 1) := by
  classical
  letI : Countable k := by
    have hc : (Set.univ : Set k).Countable := by
      refine (Set.countable_iUnion (fun f : Polynomial ℚ => (f.aroots k).toFinset.finite_toSet.countable)).mono ?_
      intro x _
      obtain ⟨f, hf, hx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x
      refine Set.mem_iUnion.mpr ⟨f, ?_⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_aroots hf).mpr hx)
    exact Set.countable_univ_iff.mp hc
  letI := stollFieldAlgebra C
  letI : ∀ x : Pts, IsDiscreteValuationRing (stollStalk C x) := stollSmoothDVR C hd
  letI : ∀ x : Pts, IsScalarTower (PadicComplex p) (stollStalk C x) C.left.functionField := stollFieldTower C
  obtain ⟨π, irr, U, ne, aff, t, δ, z, dt, forms, expand, expπ, a, R, ha₁, ha₂, hz, germ, hg, D, fin, ord, bound, all⟩ :=
    stoll_original_orders_n7 C main A f hd chart good Γ p (complexPadic_dense p) L hn rank ha gen rr
  refine ⟨π, irr, U, ne, aff, t, δ, z, dt, forms, expand, expπ, a, R, ha₁, ha₂, hz, germ, hg, D, fin, ord, ?_, bound, all⟩
  let Z := commonZeros Γ (stollCurvePoints C A f) L (PadicComplex p)
  have hf : {x : Z | D x.val ≠ 0}.Finite := fin.preimage (Subtype.val_injective.injOn)
  refine ⟨hf.toFinset, fun x => hf.mem_toFinset, ?_⟩
  rw [tsum_eq_sum (s := hf.toFinset) (fun x hx => by
    by_contra h
    exact hx (hf.mem_toFinset.mpr h))] at bound
  simpa only [Nat.add_sub_cancel] using bound
end Q484.Curve

