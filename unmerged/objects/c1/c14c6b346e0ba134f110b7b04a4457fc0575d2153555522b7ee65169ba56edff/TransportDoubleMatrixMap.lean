import Q484.CrystalFull.TransportLiftSquareDouble
namespace Q484.Crystal
open KaehlerDifferential
universe u
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

section
variable {R B C T U V S : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
  [CommRing U] [CommRing V] [CommRing S] [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra R U] [Algebra R V] [Algebra R S]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  [Algebra U S] [Algebra V S] [IsScalarTower R U S] [IsScalarTower R V S]

theorem transport_double_pure_eq (f : B →ₐ[R] U) (g : C →ₐ[R] V) (h : T →ₐ[R] S)
    (hf : ∀ x, h (algebraMap B T x) = algebraMap U S (f x))
    (hg : ∀ x, h (algebraMap C T x) = algebraMap V S (g x)) :
    traceScalarHomologyOfMaps R f g h hf hg =
      (transportPureCover f g h hf hg).homologyMap PUnit.unit PUnit.unit := by
  apply LinearMap.ext
  intro w
  apply (curveCechForms R U V S).injective
  simp only [traceScalarHomologyOfMaps,traceScalarHomology,PrimitiveCover.homologyMap,
    LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  generalize curveCechForms R B C T w = v
  induction v using Submodule.Quotient.induction_on with
  | _ z =>
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    change ((traceScalarDifferentialOfMap R f z.val.1.1,
      traceScalarDifferentialOfMap R g z.val.1.2),h z.val.2) =
      ((pdPull f z.val.1.1,pdPull g z.val.1.2),h z.val.2 - 0)
    rw [sub_zero]
    rfl
end

theorem transport_double_differential_map {R R' B B' U U' : Type u}
    [CommRing R] [CommRing R'] [CommRing B] [CommRing B'] [CommRing U] [CommRing U']
    [Algebra R R'] [Algebra R B] [Algebra R U] [Algebra R B'] [Algebra R U']
    [Algebra R' B'] [Algebra R' U'] [IsScalarTower R R' B'] [IsScalarTower R R' U']
    (f : B →ₐ[R] U) (f' : B' →ₐ[R'] U') (i : B →ₐ[R] B') (j : U →ₐ[R] U')
    (sq : ∀ a, f' (i a) = j (f a)) (w : Ω[B⁄R]) :
    pdPull f' (traceScalarDifferentialOfMap R' i w) =
      traceScalarDifferentialOfMap R' j (pdPull f w) := by
  have hw : w ∈ Submodule.span B (Set.range (D R B)) := by
    rw [span_range_derivation]
    trivial
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    rw [traceScalarDifferentialOfMap_D,pdPull_D,pdPull_D,traceScalarDifferentialOfMap_D,sq]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | smul a x _ hx =>
    rw [traceScalarDifferentialOfMap_smul,pdPull_smul,pdPull_smul,
      traceScalarDifferentialOfMap_smul,sq,hx]
end Q484.Crystal
