import Q484.CrystalFull.TransportGraphIntersection
import Q484.CrystalFull.TransportOpenLocalization
import Q484.CrystalFull.TransportDoubleRefine

namespace Q484.Crystal
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {R S T : Subalgebra k K}

noncomputable abbrev transportAlg (h : R ≤ S) : Algebra R S :=
  (Subalgebra.inclusion h).toRingHom.toAlgebra

theorem transportBaseTower (h : R ≤ S) :
    letI := transportAlg h
    IsScalarTower k R S := by
  letI := transportAlg h
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem transportSubTower (h : R ≤ S) (g : S ≤ T) :
    letI := transportAlg h
    letI := transportAlg g
    letI := transportAlg (h.trans g)
    IsScalarTower R S T := by
  letI := transportAlg h
  letI := transportAlg g
  letI := transportAlg (h.trans g)
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem transportSubAway (h : R ≤ S) (a : R) (na : a ≠ 0)
    (e : S = transportOpen R (a:K)) :
    letI := transportAlg h
    IsLocalization.Away a S := by
  subst S
  exact transport_open_localization R a na

theorem transport_sup_open (R S : Subalgebra k K) (a : K) :
    R ⊔ transportOpen S a = transportOpen (R ⊔ S) a := by
  unfold transportOpen
  rw [sup_assoc]

theorem transport_sup_product (R S : Subalgebra k K) (a d : R)
    (na : a ≠ 0) (nd : d ≠ 0) (e : R ⊔ S = transportOpen R (a:K)) :
    transportOpen R (d:K) ⊔ S = transportOpen R ((a*d:R):K) ∧
    transportOpen R (d:K) ⊔ S = transportOpen (transportOpen R (d:K)) (a:K) := by
  refine ⟨transport_intersection_left R S a.val d.val a.property d.property
    (fun h => na (Subtype.ext h)) (fun h => nd (Subtype.ext h)) e,?_⟩
  rw [← show transportOpen R (d:K) ⊔ transportOpen R (a:K) =
      transportOpen (transportOpen R (d:K)) (a:K) by
        rw [transport_sup_open,sup_eq_left.mpr (show R ≤ transportOpen R (d:K) from le_sup_left)],
    ← e,← sup_assoc,sup_eq_left.mpr (show R ≤ transportOpen R (d:K) from le_sup_left)]

noncomputable abbrev transportSubH1 (R S : Subalgebra k K) :=
  letI := transportAlg (show R ≤ R ⊔ S from le_sup_left)
  letI := transportAlg (show S ≤ R ⊔ S from le_sup_right)
  letI := transportBaseTower (show R ≤ R ⊔ S from le_sup_left)
  letI := transportBaseTower (show S ≤ R ⊔ S from le_sup_right)
  (curveCech k R S ↥(R ⊔ S : Subalgebra k K)).homology

end Q484.Crystal
