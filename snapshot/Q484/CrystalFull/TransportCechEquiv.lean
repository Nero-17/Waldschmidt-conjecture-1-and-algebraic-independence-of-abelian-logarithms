import Q484.Crystal.TraceTransportBasisScalar
namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {k B C T U V H : Type u} [CommRing k]
  [CommRing B] [CommRing C] [CommRing T] [CommRing U] [CommRing V] [CommRing H]
  [Algebra k B] [Algebra k C] [Algebra k T] [Algebra k U] [Algebra k V] [Algebra k H]
  [Algebra B T] [Algebra C T] [Algebra U H] [Algebra V H]
  [IsScalarTower k B T] [IsScalarTower k C T] [IsScalarTower k U H] [IsScalarTower k V H]
set_option maxHeartbeats 2400000

theorem transport_differential_inverse (f : B ≃ₐ[k] U) (w : Ω[B⁄k]) :
    traceScalarDifferentialOfMap k f.symm.toAlgHom
      (traceScalarDifferentialOfMap k f.toAlgHom w) = w := by
  have hw : w ∈ Submodule.span B (Set.range (D k B)) := by
    rw [span_range_derivation]
    trivial
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,rfl⟩ := hx
    rw [traceScalarDifferentialOfMap_D,traceScalarDifferentialOfMap_D]
    exact congrArg (D k B) (f.symm_apply_apply y)
  | zero => rw [map_zero,map_zero]
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul a x _ h =>
    rw [traceScalarDifferentialOfMap_smul,traceScalarDifferentialOfMap_smul,h]
    exact congrArg (fun b : B => b • x) (f.symm_apply_apply a)

theorem transport_homology_inverse (f : B ≃ₐ[k] U) (g : C ≃ₐ[k] V) (h : T ≃ₐ[k] H)
    (l : ∀ x, h (algebraMap B T x) = algebraMap U H (f x))
    (r : ∀ x, h (algebraMap C T x) = algebraMap V H (g x))
    (il : ∀ x, h.symm (algebraMap U H x) = algebraMap B T (f.symm x))
    (ir : ∀ x, h.symm (algebraMap V H x) = algebraMap C T (g.symm x))
    (w : (curveCech k B C T).homology) :
    traceScalarHomologyOfMaps k f.symm.toAlgHom g.symm.toAlgHom h.symm.toAlgHom il ir
      (traceScalarHomologyOfMaps k f.toAlgHom g.toAlgHom h.toAlgHom l r w) = w := by
  apply (curveCechForms k B C T).injective
  simp only [traceScalarHomologyOfMaps, traceScalarHomology, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  generalize curveCechForms k B C T w = v
  induction v using Submodule.Quotient.induction_on with
  | _ z =>
    apply congrArg (Submodule.Quotient.mk (p := cechBoundaries (kahlerTotalD k B C T) _
      (kahlerTotalSquare k B C T)))
    apply Subtype.ext
    exact Prod.ext (Prod.ext (transport_differential_inverse f z.val.1.1)
      (transport_differential_inverse g z.val.1.2)) (h.symm_apply_apply z.val.2)

noncomputable def transportCechEquiv (f : B ≃ₐ[k] U) (g : C ≃ₐ[k] V) (h : T ≃ₐ[k] H)
    (l : ∀ x, h (algebraMap B T x) = algebraMap U H (f x))
    (r : ∀ x, h (algebraMap C T x) = algebraMap V H (g x)) :
    (curveCech k B C T).homology ≃ₗ[k] (curveCech k U V H).homology := by
  have il : ∀ x, h.symm (algebraMap U H x) = algebraMap B T (f.symm x) := by
    intro x
    apply h.injective
    rw [h.apply_symm_apply,l,f.apply_symm_apply]
  have ir : ∀ x, h.symm (algebraMap V H x) = algebraMap C T (g.symm x) := by
    intro x
    apply h.injective
    rw [h.apply_symm_apply,r,g.apply_symm_apply]
  exact LinearEquiv.ofLinear
    (traceScalarHomologyOfMaps k f.toAlgHom g.toAlgHom h.toAlgHom l r)
    (traceScalarHomologyOfMaps k f.symm.toAlgHom g.symm.toAlgHom h.symm.toAlgHom il ir)
    (LinearMap.ext (transport_homology_inverse f.symm g.symm h.symm il ir l r))
    (LinearMap.ext (transport_homology_inverse f g h l r il ir))

end Q484.Crystal
