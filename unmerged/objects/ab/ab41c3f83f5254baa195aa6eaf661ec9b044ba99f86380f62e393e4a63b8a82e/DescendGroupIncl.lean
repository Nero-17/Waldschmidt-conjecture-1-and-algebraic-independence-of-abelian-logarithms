import Q484.HeightFull.DescendGroupTail
import Q484.HeightFull.DescendTorusTransport
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 85000

def DescendInclAt {S K J : Type} [CommRing S] [CommRing K] (b : S →+* K)
    (Z : Over (Spec (.of S))) {G : Over (Spec (.of K))}
    (e : G ≅ (Over.pullback (Spec.map (CommRingCat.ofHom b))).obj Z)
    (c : schemeTorus K J ⟶ G) : Prop :=
  letI : Algebra S K := b.toAlgebra
  ∃ incl : schemeTorus S J ⟶ Z,
    c ≫ e.hom = torusLift S K J ≫ (Over.pullback (Spec.map (CommRingCat.ofHom b))).map incl

def DescendRingLaw {R S K J : Type} [CommRing R] [CommRing S] [CommRing K]
    (a : R →+* K) (b : S →+* K) (u : R →+* S)
    (q : schemeTorus K J ≅ (Over.pullback (Spec.map (CommRingCat.ofHom a))).obj (schemeTorus R J))
    (l : schemeTorus K J ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom b))).obj (schemeTorus S J)) :
    Prop := ∀
    (w : Spec.map (CommRingCat.ofHom b) ≫ Spec.map (CommRingCat.ofHom u) =
      Spec.map (CommRingCat.ofHom a))
    (X : Over (Spec (.of R))) {G : Over (Spec (.of K))}
    (iso : G ≅ (Over.pullback (Spec.map (CommRingCat.ofHom a))).obj X)
    (c : schemeTorus K J ⟶ G),
    descendSquare (X := schemeTorus R J) (Y := X) w (q.inv ≫ c ≫ iso.hom) →
    ∃ incl : schemeTorus S J ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom u))).obj X,
      c ≫ (iso ≪≫ (goodOpenIso X _ _ _ w).symm).hom =
        l ≫ (Over.pullback (Spec.map (CommRingCat.ofHom b))).map incl

theorem descendAlgebraLaw {R S K J : Type} [CommRing R] [CommRing S] [CommRing K]
    [Algebra R S] [Algebra S K] [Algebra R K]
    (h : ∀ x : R, algebraMap S K (algebraMap R S x) = algebraMap R K x) :
    DescendRingLaw (algebraMap R K) (algebraMap S K) (algebraMap R S)
      (torusBaseChangeIso R K J) (torusLift S K J) := by
  run_tac do dbg_trace "LP_TACTIC 38"
  intro w X G iso c
  run_tac do dbg_trace "LP_TACTIC 39"
  exact descendTorusIncl (R := R) (S := S) (K := K) (J := J) h w X (G := G) iso c

theorem descendRingIncl {R S K J : Type} [CommRing R] [CommRing S] [CommRing K]
    (a : R →+* K) (b : S →+* K) (u : R →+* S)
    (h : ∀ x, b (u x) = a x) :
    letI : Algebra R K := a.toAlgebra
    letI : Algebra S K := b.toAlgebra
    DescendRingLaw a b u (torusBaseChangeIso R K J) (torusLift S K J) := by
  letI : Algebra R K := a.toAlgebra
  letI : Algebra R S := u.toAlgebra
  letI : Algebra S K := b.toAlgebra
  run_tac do dbg_trace "LP_TACTIC 50"
  exact descendAlgebraLaw (R := R) (S := S) (K := K) (J := J) h

theorem descendGroupIncl {K : Type} [Field K] [NumberField K] (i : actionRankIndex K)
    (X : Over (Spec (.of (actionRankRing i)))) [QuasiCompact X.hom] [LocallyOfFiniteType X.hom]
    [Flat X.hom] [IsSeparated X.hom]
    {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
    (iso : G ≅ (Over.pullback (descendTailBase i)).obj X)
    {J : Type} (c : schemeTorus K J ⟶ G) :
    ∀ᶠ j : actionRankIndex K in atTop,
      let Z := (Over.pullback (descendNext i j)).obj X
      let e := iso ≪≫ (goodOpenIso X _ _ _ (descendNextComm i j)).symm
      (∃ (_ : GrpObj Z) (_ : IsCommMonObj Z), IsMonHom e.hom) ∧
      DescendInclAt (actionRankIn (i ⊔ j)) Z e c := by
  letI : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
  run_tac do dbg_trace "LP_TACTIC 64"
  refine (descendGroupTail i X iso c).mono ?_
  run_tac do dbg_trace "LP_TACTIC 65"
  intro j hj
  run_tac do dbg_trace "LP_TACTIC 66"
  exact ⟨hj.1,descendRingIncl (R := actionRankRing i) (S := actionRankRing (i ⊔ j))
    (K := K) (J := J) (actionRankIn i) (actionRankIn (i ⊔ j))
    (actionRankTransition (show i ≤ i ⊔ j from le_sup_left))
    (actionRankIn_transition_apply (show i ≤ i ⊔ j from le_sup_left))
    (descendNextComm i j) X (G := G) iso c
    (descendToSquare i j (X := schemeTorus (actionRankRing i) J) (Y := X) _ hj.2)⟩

#print axioms descendGroupIncl
end Q484.HeightFull
