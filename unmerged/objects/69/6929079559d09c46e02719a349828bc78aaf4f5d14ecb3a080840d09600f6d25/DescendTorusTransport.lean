import Q484.HeightFull.GoodOpenGroup
import Q484.HeightFull.GoodOpenCoherence
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 230000

variable {R S K J : Type} [CommRing R] [CommRing S] [CommRing K]
    [Algebra R S] [Algebra S K] [Algebra R K]

theorem descendTorusCoherence (J : Type)
    (h : ∀ x : R, algebraMap S K (algebraMap R S x) = algebraMap R K x)
    (w : goodOpenSpec S K ≫ goodOpenSpec R S = goodOpenSpec R K) :
    (torusLift S K J ≫ (Over.pullback (goodOpenSpec S K)).map (torusLift R S J)) ≫
      (goodOpenIso (schemeTorus R J) (goodOpenSpec R S) (goodOpenSpec S K) (goodOpenSpec R K) w).hom = torusLift R K J := by
  run_tac do dbg_trace "LP_TACTIC 17"
  have hs : (torusScalar S K J).comp (torusScalar R S J) = torusScalar R K J := by
    apply torusRing_ext
    · intro r
      simp only [RingHom.comp_apply, scalar_comm, h]
    · intro j
      simp only [RingHom.comp_apply, scalar_var]
  run_tac do dbg_trace "LP_TACTIC 23"
  apply Over.OverMorphism.ext
  run_tac do dbg_trace "LP_TACTIC 24"
  apply pullback.hom_ext
  · rw [Over.comp_left, Category.assoc, goodOpenIso_fst, goodOpenTorus_fst, hs]
    symm; exact pullback.lift_fst _ _ _
  · exact (Over.w _).trans (Over.w _).symm

theorem descendTorusTransport
    (h : ∀ x : R, algebraMap S K (algebraMap R S x) = algebraMap R K x)
    (w : goodOpenSpec S K ≫ goodOpenSpec R S = goodOpenSpec R K)
    (X : Over (Spec (.of R))) {G : Over (Spec (.of K))}
    (iso : G ≅ (Over.pullback (goodOpenSpec R K)).obj X)
    (c : schemeTorus K J ⟶ G)
    (d : (Over.pullback (goodOpenSpec R S)).obj (schemeTorus R J) ⟶
      (Over.pullback (goodOpenSpec R S)).obj X)
    (hd : (Over.pullback (goodOpenSpec S K)).map d ≫ (goodOpenIso X (goodOpenSpec R S) (goodOpenSpec S K) (goodOpenSpec R K) w).hom =
      (goodOpenIso (schemeTorus R J) (goodOpenSpec R S) (goodOpenSpec S K) (goodOpenSpec R K) w).hom ≫
        (torusBaseChangeIso R K J).inv ≫ c ≫ iso.hom) :
    c ≫ (iso ≪≫ (goodOpenIso X (goodOpenSpec R S) (goodOpenSpec S K) (goodOpenSpec R K) w).symm).hom =
      torusLift S K J ≫ (Over.pullback (goodOpenSpec S K)).map
        ((torusBaseChangeIso R S J).hom ≫ d) := by
  run_tac do dbg_trace "LP_TACTIC 43"
  apply (cancel_mono (goodOpenIso X (goodOpenSpec R S) (goodOpenSpec S K) (goodOpenSpec R K) w).hom).mp
  run_tac do dbg_trace "LP_TACTIC 44"
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, torusBaseChangeIso_hom, Functor.map_comp, Category.assoc,
    Category.assoc, hd, ← Category.assoc (torusLift S K J), ← Category.assoc,
    descendTorusCoherence J h w, ← torusBaseChangeIso_hom, Iso.hom_inv_id_assoc]

#print axioms descendTorusCoherence
#print axioms descendTorusTransport
end Q484.HeightFull


