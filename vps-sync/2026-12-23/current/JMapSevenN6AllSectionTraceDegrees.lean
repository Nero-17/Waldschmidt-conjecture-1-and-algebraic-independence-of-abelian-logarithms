import JMapSevenN6ProjectionTraceDenominator
import JMapSevenN6SectionInverseRepresentative
import JMapSevenN6FixedTraceDegrees
import JMapSevenN6TraceCofactorDegrees
import Q484.Projection.Regular
import Q484.Projection.LocalizedClear
import Q484.Projection.Basis

open CategoryTheory AlgebraicGeometry
namespace Q484.Projection
open ProjectiveChart N6Power
noncomputable section
open scoped Classical
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

private theorem n6AllTraceVector {R B : Type} [CommRing R] [IsDomain R] [CharZero R]
    [IsIntegrallyClosed R] [CommRing B] [IsDomain B] [Algebra R B]
    [FaithfulSMul R B] [Module.Finite R B] {m : ℕ}
    (b : Module.Basis (Fin m) (FractionRing R) (FractionRing B))
    (w : Fin m → B) (A : Matrix (Fin m) (Fin m) R)
    (hw : ∀ i, algebraMap B (FractionRing B) (w i) = b i)
    (hA : (algebraMap R (FractionRing R)).mapMatrix A =
      Algebra.traceMatrix (FractionRing R) b) (x : B) :
    ∃ v : Fin m → R,
      (∀ i, algebraMap R (FractionRing R) (v i) =
        Algebra.trace (FractionRing R) (FractionRing B)
          (b i * algebraMap B (FractionRing B) x)) ∧
      (∑ i, algebraMap R B (∑ k, A.adjugate i k * v k) * w i) =
        algebraMap R B A.det * x := by
  obtain ⟨t₁,t₂,dim⟩ := fractionTower R B
  have sep : Algebra.IsSeparable (FractionRing R) (FractionRing B) := by infer_instance
  obtain ⟨_,_,_,traces⟩ := regular_trace_data (R := R) b w hw
  obtain ⟨v,hv⟩ := traces x
  exact ⟨v,hv,trace_clear b w hw x A v hA hv⟩

private theorem n6AllNormal (K H : Type) [Field K] :
    IsIntegrallyClosed (MvPolynomial H K) := UniqueFactorizationMonoid.instIsIntegrallyClosed

private theorem n6AllInverseRep {X : Scheme.{0}} (L : X.Modules)
    (h t : Γ(L,⊤)) (W V : X.Opens)
    (hw : W ≤ n6SectionStalkOpen L h) (hv : V ≤ n6SectionStalkOpen L t)
    (r : Γ(X,V)) (hr : r • n6SectionValue L t V = n6SectionValue L h V)
    (M : ℕ) (s : Γ(tensorPower L M,⊤)) :
    let x := n6SectionQuotient L h M W hw (n6SectionValue (tensorPower L M) s W)
    ∃ u : Γ(X,V), N6InverseRep (X := X) (W := W) (V := V) r M x u := by
  intro x
  have eq : (n6SectionBasisEquiv L t V hv).symm (n6SectionValue L h V) = r := by
    apply (n6SectionBasisEquiv L t V hv).injective
    rw [LinearEquiv.apply_symm_apply,n6SectionBasisEquiv_apply,hr]
  refine ⟨n6SectionQuotient L t M V hv (n6SectionValue (tensorPower L M) s V),?_⟩
  rw [← eq]
  exact n6SectionInverseRepresentative L h t W V hw hv M s

/-- The regular basis, trace matrix, discriminant and additive loss are fixed
before the power and the global section. No polynomial lift of the section is used. -/
theorem n6AllSectionTraceDegrees {g : ℕ} {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ space (Option (Fin g)) K)
    [IsFinite π] [IsDominant π] [IsReduced (space (Option (Fin g)) K)]
    [Nonempty (π ⁻¹ᵁ U K (none : Option (Fin g)))]
    (L : X.Modules) (t : Option (Fin g) → Γ(L,⊤)) :
    let i : Option (Fin g) := none
    let W := fun j : Option (Fin g) => π ⁻¹ᵁ U K j
    let r := fun j => π.app (U K j) (sectionEquiv K j (ratio K j i))
    let q := (π.app (U K i)).hom.comp (chartEquiv K i).toRingHom
    ∀ hw : ∀ j, W j ≤ n6SectionStalkOpen L (t j),
    (∀ j, r j • n6SectionValue L (t j) (W j) = n6SectionValue L (t i) (W j)) →
    letI := q.toAlgebra
    ∃ (_ : FaithfulSMul (poly K i) Γ(X,W i)) (_ : Module.Finite (poly K i) Γ(X,W i))
      (m : ℕ) (b : Module.Basis (Fin m) (frac K i) (FractionRing Γ(X,W i)))
      (w : Fin m → Γ(X,W i)) (A : Matrix (Fin m) (Fin m) (poly K i))
      (δ : Γ(X,W i)) (a : ℕ),
      (∀ l, algebraMap Γ(X,W i) (FractionRing Γ(X,W i)) (w l) = b l) ∧
      A.det ≠ 0 ∧ (toFrac K i).mapMatrix A = Algebra.traceMatrix (frac K i) b ∧
      q A.det = δ ∧ δ ≠ 0 ∧ (∀ l k, (A l k).totalDegree ≤ 2*a) ∧
      ∀ (M : ℕ) (s : Γ(tensorPower L M,⊤)),
        let x := n6SectionQuotient L (t i) M (W i) (hw i)
          (n6SectionValue (tensorPower L M) s (W i))
        ∃ v : Fin m → poly K i,
          let C := fun l => ∑ k, A.adjugate l k * v k
          (∀ l, toFrac K i (v l) = Algebra.trace (frac K i) (FractionRing Γ(X,W i))
            (b l * algebraMap Γ(X,W i) (FractionRing Γ(X,W i)) x)) ∧
          (∀ l, (v l).totalDegree ≤ M+a) ∧
          (∑ l, q (C l) * w l) = δ * x ∧
          (∀ l, (C l).totalDegree ≤ (m-1)*(2*a)+M+a) := by
  intro i W r q hw hr
  letI := q.toAlgebra
  obtain ⟨_,_,_,_,data⟩ := n6ProjectionTraceDenominator π
  obtain ⟨faith,finite,m,b,w,A,δ,hb,hd,hA,hδ,hn,_⟩ := data
  obtain ⟨a,_,degA,bound⟩ := n6FixedTraceDegrees π b w A hb hA
  refine ⟨faith,finite,m,b,w,A,δ,a,hb,hd,hA,hδ,hn,degA,?_⟩
  intro M s x
  letI : IsIntegrallyClosed (poly K i) := n6AllNormal K {j : Option (Fin g) // j ≠ i}
  obtain ⟨v,hv,clearEq⟩ :=
    n6AllTraceVector (R := poly K i) (B := Γ(X,W i)) b w A hb hA x
  have degV : ∀ l, (v l).totalDegree ≤ M+a := by
    refine bound x M v hv ?_
    intro j _
    exact n6AllInverseRep L (t i) (t j) (W i) (W j) (hw i) (hw j) (r j) (hr j) M s
  refine ⟨v,?_⟩
  intro C
  refine ⟨hv,degV,?_,(n6TraceCofactorDegrees A a degA).2.2 M v degV⟩
  exact clearEq.trans (congrArg (fun z => z * x) hδ)

#print axioms n6AllSectionTraceDegrees
end
end Q484.Projection
