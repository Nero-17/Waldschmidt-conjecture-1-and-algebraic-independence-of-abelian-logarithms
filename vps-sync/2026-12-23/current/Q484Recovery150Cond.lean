import JActualTower1652Diagonal
namespace Q484.Curve
open Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
variable {F K L : Type} {Block : Type*} [Field F] [Field K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

set_option maxHeartbeats 4400000 in
theorem recovery150RegularCond [Fintype Block] [IsAlgClosed F] [CharZero K]
    (X : Over (Spec (.of F))) (U : X.left.Opens)
    [IsDomain Γ(X.left, U)] [Algebra Γ(X.left, U) K] [IsFractionRing Γ(X.left, U) K]
    [IsScalarTower F Γ(X.left, U) K]
    (x : L → (Over.mk (fieldSpecMap F L) ⟶ X))
    (hx : ∀ z, (x z).left (⊥ : PrimeSpectrum L) ∈ U)
    (h0 : ∀ a, ambientEval U (x 0) (hx 0) a = algebraMap K L (algebraMap Γ(X.left, U) K a))
    (S : Set Γ(X.left, U)) (hs : Algebra.adjoin F S = ⊤)
    (hS : ∀ a ∈ S, DifferentiableAt L (fun z => sectionValue U a (x z).left (hx z)) 0)
    (t : Γ(X.left, U))
    (ht : (fun z => sectionValue U t (x z).left (hx z)) =ᶠ[𝓝 0]
      fun z => sectionValue U t (x 0).left (hx 0) + z)
    {J : AbelianVariety F} (Y : VectorExtension J) {q : ℕ} (C : Y.parameters (Fin q))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (good : Y.goodParameters C)
    (log : Y.points →+ (Fin q → L)) (norm : Y.normalizedLog p C log)
    (H : AddSubgroup Y.points) (trans : (Fin q → L) →L[L] E)
    (arc : L → Y.ambientPoints L)
    (cont : Tendsto (fun z => arc z - arc 0) (𝓝 0) (𝓝 0))
    (analytic : AnalyticAt L (fun z => Y.ambientCoord C (arc z - arc 0)) 0)
    (c : E)
    (hit : c ∈ Submodule.span L ((fun y => trans (log y)) '' (H : Set Y.points)))
    (proper : Submodule.span L ((fun y => trans (log y)) '' (H : Set Y.points)) ≠ ⊤) (a r : Block → ℕ)
    (e : ∀ j, (Fin (r j) ⊕ Fin (a j - r j)) ≃ Fin (a j))
    {I : Type*} (tuple : I → L) (indep : AlgebraicIndependent F tuple)
    (pick : (Σ j, Fin (r j) × Fin (a j)) ↪ I)
    (M : ∀ j, Matrix (Fin (r j)) (Fin (a j)) L)
    (coords : ∀ j k p, M j k p = tuple (pick ⟨j,k,p⟩))
    (hk : Algebra.trdeg F K ≤ 1)
    (B : Block → Type*) [∀ j, Fintype (B j)] (R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L))
    (forward : ∀ z ∈ H, ∀ j b, R j b (trans (log z)) ∈ Submodule.span L (Set.range fun k => M j k))
    (separate : ∀ y z : E, (∀ j b, R j b y = R j b z) → y = z)
    (lower : (∑ j, Fintype.card (B j) * r j) ≤
      finrank L (Submodule.span L ((fun y => trans (log y)) '' (H : Set Y.points))))
    {Invariant Regular : Type*} [AddCommGroup Invariant] [Module F Invariant]
    [AddCommGroup Regular] [Module F Regular]
    (invariantRows : ∀ j, B j → (Fin (a j) → F) →ₗ[F] Invariant)
    (independent : ∀ j b, Function.Injective (invariantRows j b))
    (pull : Invariant →ₗ[F] Regular) (pullInj : Function.Injective pull)
    (trivialize : Regular →ₗ[F] Γ(X.left, U)) (trivInj : Function.Injective trivialize)
    (Z : Scheme.{0}) (W : Z.Opens) (leftProj rightProj : Z ⟶ X.left) (D : Z ⟶ Y.total.left)
    (Δ : X.left ⟶ Z) (hp : W ≤ leftProj ⁻¹ᵁ U) (hq : W ≤ rightProj ⁻¹ᵁ U)
    (hD : W ≤ D ⁻¹ᵁ C.U) (hΔ : U ≤ Δ ⁻¹ᵁ W)
    (coeffs : Fin q → Γ(Z, W))
    (hfactor : ∀ i, D.appLE C.U W hD (C.coord i) =
      (leftProj.appLE U W hp t - rightProj.appLE U W hq t) * coeffs i)
    (pair : L → L → (Spec (.of L) ⟶ Z))
    (h₁ : ∀ w z, pair w z ≫ leftProj = (x w).left)
    (h₂ : ∀ w z, pair w z ≫ rightProj = (x z).left)
    (hdiff : ∀ w z, pair w z ≫ D = (arc w - arc z).toMul.left)
    (hdiag : ∀ z, pair z z = (x z).left ≫ Δ)
    (hw : ∀ᶠ z in 𝓝 0, ∀ᶠ w in 𝓝 z, pair w z (⊥ : PrimeSpectrum L) ∈ W)
    (hr : ∀ᶠ z in 𝓝 0, ContinuousAt (fun w i => diagonalValue W (coeffs i) (pair w z)) z)
    (weights : ∀ j, B j → Fin (a j) → Fin q → F)
    (rowFormula : ∀ j b k (u : Fin q → L), R j b (trans u) k =
      ∑ i, algebraMap F L (weights j b k i) * u i)
    (sectionFormula : ∀ j b k, trivialize (pull (invariantRows j b (Pi.single k 1))) =
      ∑ i, algebraMap F Γ(X.left, U) (weights j b k i) * Δ.appLE W U hΔ (coeffs i))
    (b₀ : ∀ j, B j)
    (n d m g rank : ℕ) (ha : ∀ j, a j = d * n) (hwidth : ∀ j, r j = m * n)
    (hg : g = Fintype.card Block * n * (d * n))
    (hrank : rank = Fintype.card Block * n * (m * n)) (hgap : rank + 2 ≤ g) :
    ∃ f : L → E, AnalyticAt L f 0 ∧ f 0 = c ∧
      ambientLogPrimitive Y C arc trans.toLinearMap c f ∧
      (∀ᶠ z in 𝓝 0, ∀ y, restrictPoints Y.total (fieldPointArrow F L) y = arc z - arc 0 →
        f z = c + trans (log y)) ∧
      ExactIntegralOrder (Submodule.span L ((fun y => trans (log y)) '' (H : Set Y.points)))
        (localIntegralTaylor f) 1 := by
  -- Conditional N49. The actual invariant rows, pullback, trivialization on U,
  -- and the two coefficient identities remain geometric inputs.
  let forms : ∀ j, B j → (Fin (a j) → F) →ₗ[F] Γ(X.left,U) :=
    fun j b => (trivialize.comp pull).comp (invariantRows j b)
  have ind : ∀ j b, Function.Injective (forms j b) := by
    intro j b v w h
    exact independent j b (pullInj (trivInj h))
  refine tower1652Diagonal X U x hx h0 S hs hS t ht Y C p good log norm H trans arc cont
    analytic c hit proper a r e tuple indep pick M coords hk B R forward separate lower
    forms ind Z W leftProj rightProj D Δ hp hq hD hΔ coeffs hfactor pair h₁ h₂ hdiff
    hdiag hw hr ?_ b₀ n d m g rank ha hwidth hg hrank hgap
  intro j b k
  apply Filter.Eventually.of_forall
  intro z
  change R j b (trans (fun i => ambientEval U (x z) (hx z)
    (Δ.appLE W U hΔ (coeffs i)))) k =
    ambientEval U (x z) (hx z) (trivialize (pull (invariantRows j b (Pi.single k 1))))
  rw [rowFormula, sectionFormula, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, AlgHom.commutes]

#print axioms recovery150RegularCond
end Q484.Curve
