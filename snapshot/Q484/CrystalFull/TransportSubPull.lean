import Q484.CrystalFull.TransportSubRefine
namespace Q484.Crystal
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
set_option maxHeartbeats 2000000

noncomputable def transportSubPull (R C U V : Subalgebra k K)
    (l : R →ₐ[k] U) (r : C →ₐ[k] V)
    (h : ↥(R ⊔ C : Subalgebra k K) →ₐ[k] ↥(U ⊔ V : Subalgebra k K))
    (hl : ∀ x : R, h (Subalgebra.inclusion le_sup_left x) = Subalgebra.inclusion le_sup_left (l x))
    (hr : ∀ y : C, h (Subalgebra.inclusion le_sup_right y) = Subalgebra.inclusion le_sup_right (r y)) :
    transportSubH1 R C →ₗ[k] transportSubH1 U V := by
  letI := transportAlg (show R ≤ R ⊔ C from le_sup_left)
  letI := transportAlg (show C ≤ R ⊔ C from le_sup_right)
  letI := transportBaseTower (show R ≤ R ⊔ C from le_sup_left)
  letI := transportBaseTower (show C ≤ R ⊔ C from le_sup_right)
  letI := transportAlg (show U ≤ U ⊔ V from le_sup_left)
  letI := transportAlg (show V ≤ U ⊔ V from le_sup_right)
  letI := transportBaseTower (show U ≤ U ⊔ V from le_sup_left)
  letI := transportBaseTower (show V ≤ U ⊔ V from le_sup_right)
  exact traceScalarHomologyOfMaps k l r h hl hr

end Q484.Crystal
