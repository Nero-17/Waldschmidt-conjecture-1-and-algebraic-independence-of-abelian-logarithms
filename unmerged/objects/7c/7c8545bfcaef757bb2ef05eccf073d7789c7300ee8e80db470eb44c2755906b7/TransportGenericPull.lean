import Q484.CrystalFull.TransportGenericIndependent

namespace Q484.Crystal
open KaehlerDifferential

theorem transport_pd_comp {k A B C : Type*} [CommRing k] [CommRing A] [CommRing B]
    [CommRing C] [Algebra k A] [Algebra k B] [Algebra k C]
    (f : A →ₐ[k] B) (g : B →ₐ[k] C) (w : KaehlerDifferential k A) :
    pdPull g (pdPull f w) = pdPull (g.comp f) w := by
  have hw : w ∈ Submodule.span A (Set.range (D k A)) := by
    rw [span_range_derivation]
    trivial
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,rfl⟩ := hx
    rw [pdPull_D,pdPull_D,pdPull_D]
    rfl
  | zero => rw [map_zero,map_zero,map_zero]
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy,map_add]
  | smul a x _ h => rw [pdPull_smul,pdPull_smul,h,pdPull_smul]; rfl

variable {k : Type*} [Field k] [CharZero k]
  (X Y Z : WeierstrassCurve.Affine k) [X.IsElliptic] [Y.IsElliptic] [Z.IsElliptic]
set_option maxHeartbeats 2200000

noncomputable def transportGenericForm (p : k × k) :
    KaehlerDifferential k X.FunctionField :=
  KaehlerDifferential.map k k X.CoordinateRing X.FunctionField
    ((traceTransportBasis X).vector p).val.1.1

def transportGenericPull (f : X.FunctionField →ₐ[k] Y.FunctionField) (p q : k × k) : Prop :=
  ∃ x, pdPull f (transportGenericForm X p) - transportGenericForm Y q = D k Y.FunctionField x

theorem transport_generic_comp
    (f : X.FunctionField →ₐ[k] Y.FunctionField) (g : Y.FunctionField →ₐ[k] Z.FunctionField)
    {p q r : k × k} (hf : transportGenericPull X Y f p q) (hg : transportGenericPull Y Z g q r) :
    transportGenericPull X Z (g.comp f) p r := by
  obtain ⟨x,hx⟩ := hf
  obtain ⟨y,hy⟩ := hg
  refine ⟨g x + y,?_⟩
  rw [map_add,← pdPull_D,← hx,← hy,map_sub,transport_pd_comp]
  abel

theorem transport_generic_pull_unique (f : X.FunctionField →ₐ[k] Y.FunctionField)
    {p q r : k × k} (hq : transportGenericPull X Y f p q) (hr : transportGenericPull X Y f p r) :
    q = r := by
  obtain ⟨x,hx⟩ := hq
  obtain ⟨y,hy⟩ := hr
  exact transport_generic_unique Y q r _ x y hx hy

end Q484.Crystal
