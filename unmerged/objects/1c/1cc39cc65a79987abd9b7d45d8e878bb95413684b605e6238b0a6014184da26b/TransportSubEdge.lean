import Q484.CrystalFull.TransportEdge
import Q484.CrystalFull.TransportSubPull
namespace Q484.Crystal
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
set_option maxHeartbeats 2000000

noncomputable def transportSubEdge (R C : Subalgebra k K) :
    transportSubH1 R C →ₗ[k] transportFormsMod k K := by
  letI := transportAlg (show R ≤ R ⊔ C from le_sup_left)
  letI := transportAlg (show C ≤ R ⊔ C from le_sup_right)
  letI := transportBaseTower (show R ≤ R ⊔ C from le_sup_left)
  letI := transportBaseTower (show C ≤ R ⊔ C from le_sup_right)
  exact (transportModPull R.val).comp (transportEdge k R C ↥(R ⊔ C : Subalgebra k K))

theorem transport_sub_edge_pull (R C U V : Subalgebra k K)
    (l : R →ₐ[k] U) (r : C →ₐ[k] V)
    (h : ↥(R ⊔ C : Subalgebra k K) →ₐ[k] ↥(U ⊔ V : Subalgebra k K))
    (hl : ∀ x : R, h (Subalgebra.inclusion le_sup_left x) = Subalgebra.inclusion le_sup_left (l x))
    (hr : ∀ y : C, h (Subalgebra.inclusion le_sup_right y) = Subalgebra.inclusion le_sup_right (r y))
    (p : K →ₐ[k] K) (hp : ∀ x : R, (l x : K) = p (x : K))
    (w : transportSubH1 R C) :
    transportSubEdge U V (transportSubPull R C U V l r h hl hr w) =
      transportModPull p (transportSubEdge R C w) := by
  letI := transportAlg (show R ≤ R ⊔ C from le_sup_left)
  letI := transportAlg (show C ≤ R ⊔ C from le_sup_right)
  letI := transportBaseTower (show R ≤ R ⊔ C from le_sup_left)
  letI := transportBaseTower (show C ≤ R ⊔ C from le_sup_right)
  letI := transportAlg (show U ≤ U ⊔ V from le_sup_left)
  letI := transportAlg (show V ≤ U ⊔ V from le_sup_right)
  letI := transportBaseTower (show U ≤ U ⊔ V from le_sup_left)
  letI := transportBaseTower (show V ≤ U ⊔ V from le_sup_right)
  have e : U.val.comp l = p.comp R.val := AlgHom.ext hp
  simp only [transportSubEdge,transportSubPull,LinearMap.comp_apply,transport_mod_comp]
  exact (congrArg (transportModPull U.val) (transport_edge_maps l r h hl hr w)).trans
    ((transport_mod_comp l U.val _).trans (by rw [e]))

end Q484.Crystal
