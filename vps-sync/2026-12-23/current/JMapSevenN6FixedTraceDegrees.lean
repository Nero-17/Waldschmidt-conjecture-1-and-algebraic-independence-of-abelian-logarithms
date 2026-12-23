import JMapSevenN6CommonInverseRepresentatives
import JMapSevenN6ScaledChartIntegral
import JMapSevenN6TraceStandardDegree

open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace Q484.Projection
open ProjectiveChart
noncomputable section
open scoped Classical
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- The transition equation on the intersection in the order used by the
restriction to the function field of the first chart. -/
def N6InverseRep {X : Scheme.{0}} {W V : X.Opens} (r : Γ(X,V))
    (M : ℕ) (x : Γ(X,W)) (u : Γ(X,V)) : Prop :=
  let res₀ := (X.presheaf.map (homOfLE (inf_le_left : W ⊓ V ≤ W)).op).hom
  let resJ := (X.presheaf.map (homOfLE (inf_le_right : W ⊓ V ≤ V)).op).hom
  resJ u = (resJ r)^M * res₀ x

private theorem n6RepTransfer {X : Scheme.{0}} {W V O : X.Opens}
    (r : Γ(X,V)) (M : ℕ) (x : Γ(X,W)) (u : Γ(X,V))
    (hV : O ≤ V) (hW : O ≤ W) (eq : O = W ⊓ V)
    (hu : X.presheaf.map (homOfLE hV).op u =
      X.presheaf.map (homOfLE hV).op (r^M) * X.presheaf.map (homOfLE hW).op x) :
    N6InverseRep (X := X) (W := W) (V := V) r M x u := by
  subst O
  rw [map_pow] at hu
  exact hu

theorem n6FixedTraceDegrees {g : ℕ} {K : Type} [Field K] [CharZero K]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ space (Option (Fin g)) K)
    [IsFinite π] [IsDominant π] [IsReduced (space (Option (Fin g)) K)]
    [Nonempty (π ⁻¹ᵁ U K (none : Option (Fin g)))] :
    let i : Option (Fin g) := none
    let W := fun j : Option (Fin g) => π ⁻¹ᵁ U K j
    let r := fun j => π.app (U K j) (sectionEquiv K j (ratio K j i))
    let q := (π.app (U K i)).hom.comp (chartEquiv K i).toRingHom
    letI := q.toAlgebra
    ∀ [FaithfulSMul (poly K i) Γ(X,W i)] [Module.Finite (poly K i) Γ(X,W i)]
      {m : ℕ} (b : Module.Basis (Fin m) (frac K i) (FractionRing Γ(X,W i)))
      (w : Fin m → Γ(X,W i)) (A : Matrix (Fin m) (Fin m) (poly K i))
      (hb : ∀ l, algebraMap Γ(X,W i) (FractionRing Γ(X,W i)) (w l) = b l)
      (hA : (toFrac K i).mapMatrix A = Algebra.traceMatrix (frac K i) b),
    ∃ a : ℕ,
      (∀ j, ∃ u : Fin m → Γ(X,W j), ∀ l,
        N6InverseRep (X := X) (W := W i) (V := W j) (r j) a (w l) (u l)) ∧
      (∀ l k, (A l k).totalDegree ≤ 2*a) ∧
      ∀ (x : Γ(X,W i)) (M : ℕ) (v : Fin m → poly K i),
        (∀ l, toFrac K i (v l) = Algebra.trace (frac K i) (FractionRing Γ(X,W i))
          (b l * algebraMap Γ(X,W i) (FractionRing Γ(X,W i)) x)) →
        (∀ j, j ≠ i → ∃ u : Γ(X,W j),
          N6InverseRep (X := X) (W := W i) (V := W j) (r j) M x u) →
        ∀ l, (v l).totalDegree ≤ M+a := by
  intro i W r q
  letI := q.toAlgebra
  intro faithful finite m b w A hb hA
  obtain ⟨tower₁,tower₂,dim⟩ := fractionTower (poly K i) Γ(X,W i)
  obtain ⟨a,reps⟩ := n6CommonInverseRepresentatives π w
  have basisRep (j : Option (Fin g)) : ∃ u : Fin m → Γ(X,W j), ∀ l,
      N6InverseRep (X := X) (W := W i) (V := W j) (r j) a (w l) (u l) := by
    obtain ⟨u,h,eq,hu⟩ := reps j
    refine ⟨u,fun l => ?_⟩
    exact n6RepTransfer (X := X) (W := W i) (V := W j) (r j) a (w l) (u l)
      (X.basicOpen_le (r j)) h (eq.trans (inf_comm _ _)) (hu l)
  have both (x : Γ(X,W i)) (M : ℕ) (v : Fin m → poly K i)
      (hv : ∀ l, toFrac K i (v l) = Algebra.trace (frac K i) (FractionRing Γ(X,W i))
        (b l * algebraMap Γ(X,W i) (FractionRing Γ(X,W i)) x))
      (hx : ∀ j, j ≠ i → ∃ u : Γ(X,W j),
        N6InverseRep (X := X) (W := W i) (V := W j) (r j) M x u) :
      (∀ l k, (A l k).totalDegree ≤ 2*a) ∧ ∀ l, (v l).totalDegree ≤ M+a := by
    refine n6TraceStandardDegree (F := K) (σ := {j : Option (Fin g) // j ≠ i})
      (B := Γ(X,W i)) (L := FractionRing Γ(X,W i)) b w hb x A v hA hv a M ?_
    rintro ⟨⟨j,hj⟩⟩
    obtain ⟨u,hu⟩ := basisRep j
    obtain ⟨y,hy⟩ := hx j hj
    obtain ⟨_,_,_,_,_,scaled⟩ := n6ScaledChartIntegral π j hj
    refine ⟨⟨j,hj⟩,?_,scaled M x y hy⟩
    intro l
    rw [← hb l]
    exact scaled a (w l) (u l) (hu l)
  refine ⟨a,basisRep,?_,fun x M v hv hx => (both x M v hv hx).2⟩
  refine (both 0 0 (fun _ => 0) ?_ ?_).1
  · intro l
    simp
  · intro j _
    refine ⟨0,?_⟩
    simp [N6InverseRep]

#print axioms n6FixedTraceDegrees
end
end Q484.Projection
