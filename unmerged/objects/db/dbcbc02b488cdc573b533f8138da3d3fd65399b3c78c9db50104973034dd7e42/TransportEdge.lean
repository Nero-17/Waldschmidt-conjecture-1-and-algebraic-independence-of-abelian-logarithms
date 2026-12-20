import Q484.CrystalFull.TransportDoubleGeneric
import Q484.CrystalFull.TransportStandardEmbedding
namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {k B C T U V H : Type u} [CommRing k]
  [CommRing B] [CommRing C] [CommRing T] [CommRing U] [CommRing V] [CommRing H]
  [Algebra k B] [Algebra k C] [Algebra k T] [Algebra k U] [Algebra k V] [Algebra k H]
  [Algebra B T] [Algebra C T] [Algebra U H] [Algebra V H]
  [IsScalarTower k B T] [IsScalarTower k C T] [IsScalarTower k U H] [IsScalarTower k V H]
set_option maxHeartbeats 2400000

noncomputable abbrev transportFormsMod (k B : Type u) [CommRing k] [CommRing B]
    [Algebra k B] := Ω[B⁄k] ⧸ LinearMap.range (D k B).toLinearMap

noncomputable def transportModPull (f : B →ₐ[k] U) :
    transportFormsMod k B →ₗ[k] transportFormsMod k U := by
  refine Submodule.mapQ _ _ (pdPull f) ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨f x,(pdPull_D f x).symm⟩

theorem transport_mod_comp (f : B →ₐ[k] U) (g : U →ₐ[k] V) (w : transportFormsMod k B) :
    transportModPull g (transportModPull f w) = transportModPull (g.comp f) w := by
  induction w using Submodule.Quotient.induction_on with
  | _ z =>
    exact congrArg (Submodule.Quotient.mk (p := LinearMap.range (D k V).toLinearMap))
      (transport_pd_comp f g z)

noncomputable def transportEdge (k B C T : Type u) [CommRing k] [CommRing B]
    [CommRing C] [CommRing T] [Algebra k B] [Algebra k C] [Algebra k T]
    [Algebra B T] [Algebra C T] [IsScalarTower k B T] [IsScalarTower k C T] :
    (curveCech k B C T).homology →ₗ[k] transportFormsMod k B :=
  (transportLeft k B C T).comp (curveCechForms k B C T).toLinearMap

theorem transport_edge_maps (f : B →ₐ[k] U) (g : C →ₐ[k] V) (h : T →ₐ[k] H)
    (l : ∀ x, h (algebraMap B T x) = algebraMap U H (f x))
    (r : ∀ x, h (algebraMap C T x) = algebraMap V H (g x))
    (w : (curveCech k B C T).homology) :
    transportEdge k U V H (traceScalarHomologyOfMaps k f g h l r w) =
      transportModPull f (transportEdge k B C T w) := by
  simp only [transportEdge,traceScalarHomologyOfMaps,traceScalarHomology,
    LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  generalize curveCechForms k B C T w = v
  induction v using Submodule.Quotient.induction_on with
  | _ z => rfl

end Q484.Crystal
