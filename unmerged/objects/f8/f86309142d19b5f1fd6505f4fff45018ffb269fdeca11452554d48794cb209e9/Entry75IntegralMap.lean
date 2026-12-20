import Q484.JointCrystal.Entry75DeuringAt
import Q484.JointCrystal.Entry75SchemeGraph
import Q484.Crystal.TraceCanonicalAction

open CategoryTheory AlgebraicGeometry
namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull IsLocalRing
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def entry75IntegralMap {K : Type} [Field K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (W : WeierstrassCurve.Affine B) (E : WeierstrassCurve K) [E.IsElliptic]
    (D : WeierstrassCurve (ResidueField B)) [D.IsElliptic]
    (he : E = W.map B.toSubring.subtype) (hd : D = W.map (residue B))
    (b : AddMonoid.End D.toAffine.Point) : Prop :=
  ∃ (X : Scheme.{0}) (j : Spec (.of W.CoordinateRing) ⟶ X) (_ : IsOpenImmersion j)
    (p : X ⟶ Spec (.of ↥B)) (o : Spec (.of ↥B) ⟶ X) (_ : IsClosedImmersion o)
    (_ : o ≫ p = 𝟙 _) (outside : Disjoint (Set.range o) (Set.range j)),
    Set.range o ∪ Set.range j = Set.univ ∧
    j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap B W.CoordinateRing)) ∧
    ∃ m : X ⟶ X, m ≫ p = p ∧ o ≫ m = o ∧
      ∃ add : (Spec (.of K) ⟶ X) → (Spec (.of K) ⟶ X) → (Spec (.of K) ⟶ X),
        (∀ P Q, (traceCanonicalChart B.toSubring.subtype W j E he o outside).point (P+Q) =
          add ((traceCanonicalChart B.toSubring.subtype W j E he o outside).point P)
            ((traceCanonicalChart B.toSubring.subtype W j E he o outside).point Q)) ∧
        (∀ P Q : Spec (.of K) ⟶ X,
          P ≫ p = Spec.map (CommRingCat.ofHom B.toSubring.subtype) →
          Q ≫ p = Spec.map (CommRingCat.ofHom B.toSubring.subtype) →
          add P Q ≫ m = add (P ≫ m) (Q ≫ m)) ∧
        ∀ P, (traceCanonicalChart (residue B) W j D hd o outside).point P ≫ m =
          (traceCanonicalChart (residue B) W j D hd o outside).point (b P)

theorem entry75IntegralMap.graph {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (W : WeierstrassCurve.Affine B) (E : WeierstrassCurve K) [E.IsElliptic]
    (D : WeierstrassCurve (ResidueField B)) [D.IsElliptic]
    (he : E = W.map B.toSubring.subtype) (hd : D = W.map (residue B))
    (b : AddMonoid.End D.toAffine.Point) (nz : b ≠ 0)
    (extension : entry75IntegralMap B W E D he hd b) :
    ∃ (a : AddMonoid.End E.toAffine.Point) (T : Bool × Bool → MvPolynomial Bool B),
      represents E (MvPolynomial.map B.toSubring.subtype ∘ T) a ∧
      represents D (MvPolynomial.map (residue B) ∘ T) b := by
  obtain ⟨X,j,oj,p,o,co,sectionO,outside,cover,hj,m,hm,zero,add,law,hom,spec⟩ := extension
  obtain ⟨a,gen,_⟩ := trace_canonical_action (B := ↥B) B.toSubring.subtype W W j j E E
    he he o o outside outside cover m p sectionO zero (by rw [hm,hj]) hj add add law law
    (fun P Q hP hQ => hom P Q (by rwa [hm] at hP) (by rwa [hm] at hQ))
  exact ⟨a,entry75SchemeGraph B W E D he hd a b nz j p o outside hj m hm gen spec⟩

#print axioms entry75IntegralMap.graph
end Q484.JointCrystal
