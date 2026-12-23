import JMapSevenN6DenTraceCommon
import Q484.Projection.Finite
import Q484.Projection.BasisTrace
import Q484.Projection.ProjectiveChartEquiv

open CategoryTheory AlgebraicGeometry
namespace Q484.Projection
open ProjectiveChart
noncomputable section
open scoped Classical
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

/- The algebra on sections is that of q. The basis and discriminant are
chosen before the open, finite indexing type and family of sections. -/
def N6TraceDenominatorOn {X : Scheme.{0}} {W : X.Opens}
    {R : Type} [CommRing R] [IsDomain R] [IsDomain Γ(X, W)]
    (q : R →+* Γ(X, W)) : Prop :=
  letI := q.toAlgebra
  ∃ (_ : FaithfulSMul R Γ(X, W)) (_ : Module.Finite R Γ(X, W))
    (m : ℕ) (b : Module.Basis (Fin m) (FractionRing R) (FractionRing Γ(X, W)))
    (w : Fin m → Γ(X, W)) (A : Matrix (Fin m) (Fin m) R) (δ : Γ(X, W)),
    (∀ i, algebraMap Γ(X, W) (FractionRing Γ(X, W)) (w i) = b i) ∧
    A.det ≠ 0 ∧
    (algebraMap R (FractionRing R)).mapMatrix A = Algebra.traceMatrix (FractionRing R) b ∧
    q A.det = δ ∧ δ ≠ 0 ∧
    ∀ (V : X.Opens) (J : Type) [Finite J] (s : J → Γ(X, V)) (h : X.basicOpen δ ≤ V),
      let res := X.presheaf.map (homOfLE (X.basicOpen_le δ)).op
      let val := X.presheaf.map (homOfLE h).op
      ∃ (n : ℕ) (y : J → Γ(X, W)) (v : J → Fin m → R),
        q A.det ≠ 0 ∧ ∀ j,
        res (y j) = res (δ^n) * val (s j) ∧
        (∀ i, algebraMap R (FractionRing R) (v j i) =
          Algebra.trace (FractionRing R) (FractionRing Γ(X, W))
            (b i * algebraMap Γ(X, W) (FractionRing Γ(X, W)) (y j))) ∧
        (∑ i, q (∑ k, A.adjugate i k * v j k) * w i) = δ * y j ∧
        res (∑ i, q (∑ k, A.adjugate i k * v j k) * w i) =
          res (δ^(n+1)) * val (s j)

private theorem n6TraceOnAffine {X : Scheme.{0}} {W : X.Opens}
    (hW : IsAffineOpen W) {R : Type} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CharZero R] [IsDomain Γ(X, W)]
    (q : R →+* Γ(X, W)) (hi : Function.Injective q) (hf : q.Finite) :
    N6TraceDenominatorOn (X := X) (W := W) q := by
  letI := q.toAlgebra
  have faithful : FaithfulSMul R Γ(X, W) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  have finite : Module.Finite R Γ(X, W) := hf
  obtain ⟨m,b,w,A,hw,hd,hA⟩ := fraction_trace_basis R Γ(X, W)
  obtain ⟨tower₁,tower₂,dim⟩ := fractionTower R Γ(X, W)
  have sep : Algebra.IsSeparable (FractionRing R) (FractionRing Γ(X, W)) := by
    infer_instance
  have hn : q A.det ≠ 0 := fun e => hd (hi (e.trans (map_zero q).symm))
  refine ⟨faithful,finite,m,b,w,A,q A.det,hw,hd,hA,rfl,hn,?_⟩
  intro V J inst s h
  exact n6DenTraceCommon (R := R) (K := FractionRing R) (L := FractionRing Γ(X, W))
    hW b w hw A hA (q A.det) rfl hn h s

/-- TeX 864. The actual none chart of the given projection, with
coordinates pulled back from its homogeneous ratios. -/
theorem n6ProjectionTraceDenominator {g : ℕ} {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ space (Option (Fin g)) K)
    [IsFinite π] [IsDominant π] [IsReduced (space (Option (Fin g)) K)]
    [Nonempty (π ⁻¹ᵁ U K (none : Option (Fin g)))] :
    let i : Option (Fin g) := none
    let W := π ⁻¹ᵁ U K i
    let q := (π.app (U K i)).hom.comp (chartEquiv K i).toRingHom
    IsAffineOpen W ∧ Function.Injective q ∧ q.Finite ∧
    (∀ j : {j : Option (Fin g) // j ≠ i},
      q (MvPolynomial.X j) = π.app (U K i) (sectionEquiv K i (ratio K i j.val))) ∧
    N6TraceDenominatorOn (X := X) (W := W) q := by
  intro i W q
  have dom := IsSchemeTheoreticallyDominant.of_isDominant π
  obtain ⟨hW,hfin⟩ := finiteAffine π (U K i) (affine_U K i)
  have hi : Function.Injective q := (π.app_injective (U K i)).comp (chartEquiv K i).injective
  have hf : q.Finite := hfin.comp
    (RingHom.Finite.of_surjective (chartEquiv K i).toRingHom (chartEquiv K i).surjective)
  refine ⟨hW,hi,hf,?_,?_⟩
  · intro j
    exact congrArg (π.app (U K i)).hom (chartEquiv_X K i j)
  · have normal : IsIntegrallyClosed (poly K i) :=
      UniqueFactorizationMonoid.instIsIntegrallyClosed
    exact n6TraceOnAffine hW q hi hf

#print axioms n6ProjectionTraceDenominator
end
end Q484.Projection
