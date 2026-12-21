import Q484.Curve.GenericSimpleOrder
import Q484.Curve.AffineGerm
import Q484.Curve.SeparatingTangent

namespace Q484.Curve
open Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] sectionAlgebra
variable {F K L : Type} {ι : Type*} [Field F] [Field K]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

set_option maxHeartbeats 1600000 in
theorem tower1647AffineSimple [Fintype ι] [IsAlgClosed F] [CharZero K]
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
    {G : Type*} [AddCommGroup G] (H : AddSubgroup G) (logMap : G →+ E)
    (f : L → E) (hf : AnalyticAt L f 0)
    (hit : f 0 ∈ Submodule.span L (logMap '' (H : Set G)))
    (proper : Submodule.span L (logMap '' (H : Set G)) ≠ ⊤) (a r : ι → ℕ)
    (e : ∀ j, (Fin (r j) ⊕ Fin (a j - r j)) ≃ Fin (a j))
    (M : ∀ j, Matrix (Fin (r j)) (Fin (a j)) L)
    (generic : AlgebraicIndependent F (fun s : Σ j, Fin (r j) × Fin (a j) =>
      M s.1 s.2.1 s.2.2))
    (hk : Algebra.trdeg F K ≤ 1)
    (B : ι → Type*) (R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L))
    (forward : ∀ z ∈ H, ∀ j b, R j b (logMap z) ∈ Submodule.span L (Set.range fun k => M j k))
    (back : ∀ y, (∀ j b, R j b y ∈ Submodule.span L (Set.range fun k => M j k)) →
      y ∈ Submodule.span L (logMap '' (H : Set G)))
    (forms : ∀ j, B j → (Fin (a j) → F) →ₗ[F] Γ(X.left, U))
    (ind : ∀ j b, Function.Injective (forms j b))
    (ω : L → L) (v : L) (hn : ω 0 ≠ 0) (hω : HasDerivAt ω v 0)
    (regular : ∀ j b p, (fun z => R j b (deriv f z) p) =ᶠ[𝓝 0]
      fun z => ω z * sectionValue U (forms j b (Pi.single p 1)) (x z).left (hx z))
    (b₀ : ∀ j, B j)
    (n d m g rank : ℕ) (ha : ∀ j, a j = d * n) (hwidth : ∀ j, r j = m * n)
    (hg : g = Fintype.card ι * n * (d * n))
    (hrank : rank = Fintype.card ι * n * (m * n)) (hgap : rank + 2 ≤ g) :
    ExactIntegralOrder (Submodule.span L (logMap '' (H : Set G))) (localIntegralTaylor f) 1 := by
  let ge := fun z => ambientEval U (x z) (hx z)
  have hge : Function.Injective (ge 0) := by
    intro a b hab
    change ambientEval U (x 0) (hx 0) a = ambientEval U (x 0) (hx 0) b at hab
    rw [h0,h0] at hab
    exact IsFractionRing.injective Γ(X.left, U) K ((algebraMap K L).injective hab)
  have hd := affineGerm_generators ge S hs hS
  let V := Submodule.span L (logMap '' (H : Set G))
  have hzero : f 0 ∈ V := hit
  have rows : ∀ y, y ∈ V ↔ ∀ j b, R j b y ∈ Submodule.span L (Set.range fun k => M j k) := by
    intro y
    refine ⟨?_,back y⟩
    intro hy j b
    have hle : V ≤ (Submodule.span L (Set.range fun k => M j k)).comap (R j b) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨z,hz,rfl⟩
      exact forward z hz j b
    exact hle hy
  let A := fun j b => (IsScalarTower.toAlgHom F Γ(X.left, U) K).toLinearMap.comp (forms j b)
  have hi : ∀ j b, Function.Injective (A j b) :=
    fun j b => (IsFractionRing.injective Γ(X.left, U) K).comp (ind j b)
  let ev : L → K → L := affineGermEval ge
  let param := algebraMap Γ(X.left, U) K t
  have hw : HasDerivAt (fun z => ev z param) 1 0 :=
    ((hasDerivAt_id' (0 : L)).const_add (sectionValue U t (x 0).left (hx 0))).congr_of_eventuallyEq
      ((affineGermEval_regular (K := K) ge hge hd t).trans ht)
  have hc : ∀ b : F, (fun z => ev z (algebraMap F K b)) =ᶠ[𝓝 0] fun _ => algebraMap F L b := by
    intro b
    rw [IsScalarTower.algebraMap_apply F Γ(X.left, U) K]
    exact (affineGermEval_regular (K := K) ge hge hd (algebraMap F Γ(X.left, U) b)).trans
      (Eventually.of_forall fun z => (ge z).commutes b)
  have hev := affineGermEval_zero ge h0
  have hdiff := affineGermEval_differentiable (K := K) ge hge hd
  have hadd := affineGermEval_add (K := K) ge hge hd
  have hmul := affineGermEval_mul (K := K) ge hge hd
  obtain ⟨δ,hδ⟩ := curve_evaluation_derivation ev hev hdiff hc hadd hmul
  have hnz : deriv (fun z => ev z param) 0 ≠ 0 := by rw [hw.deriv]; exact one_ne_zero
  obtain ⟨D,hD⟩ := separating_tangent δ param (by rw [← (hδ param).deriv]; exact hnz)
  refine generic_matrix_simple_order V f hf hzero proper a r e M generic hk B R rows A hi
    D param hD ω ev v hn hω hev hnz hdiff hc hadd hmul ?_ b₀ n d m g rank ha hwidth hg hrank hgap
  intro j b p
  exact (regular j b p).trans ((EventuallyEq.refl _ ω).mul
    (affineGermEval_regular (K := K) ge hge hd (forms j b (Pi.single p 1))).symm)

#print axioms tower1647AffineSimple
end Q484.Curve
