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
section
variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
  {B C T B' C' T' : Type u}
  [CommRing B] [CommRing C] [CommRing T] [CommRing B'] [CommRing C'] [CommRing T']
  [Algebra R B] [Algebra R C] [Algebra R T] [Algebra R B'] [Algebra R C'] [Algebra R T']
  [Algebra R' B'] [Algebra R' C'] [Algebra R' T']
  [IsScalarTower R R' B'] [IsScalarTower R R' C'] [IsScalarTower R R' T']
  [Algebra B T] [Algebra C T] [Algebra B' T'] [Algebra C' T']
  [IsScalarTower R B T] [IsScalarTower R C T]
  [IsScalarTower R' B' T'] [IsScalarTower R' C' T']
  {U V S U' V' S' : Type u}
  [CommRing U] [CommRing V] [CommRing S] [CommRing U'] [CommRing V'] [CommRing S']
  [Algebra R U] [Algebra R V] [Algebra R S] [Algebra R U'] [Algebra R V'] [Algebra R S']
  [Algebra R' U'] [Algebra R' V'] [Algebra R' S']
  [IsScalarTower R R' U'] [IsScalarTower R R' V'] [IsScalarTower R R' S']
  [Algebra U S] [Algebra V S] [Algebra U' S'] [Algebra V' S']
  [IsScalarTower R U S] [IsScalarTower R V S]
  [IsScalarTower R' U' S'] [IsScalarTower R' V' S']
theorem transport_double_cover_map
    (a : B →ₐ[R] U) (b : C →ₐ[R] V) (c : T →ₐ[R] S)
    (ha : ∀ x, c (algebraMap B T x) = algebraMap U S (a x))
    (hb : ∀ x, c (algebraMap C T x) = algebraMap V S (b x))
    (a' : B' →ₐ[R'] U') (b' : C' →ₐ[R'] V') (c' : T' →ₐ[R'] S')
    (ha' : ∀ x, c' (algebraMap B' T' x) = algebraMap U' S' (a' x))
    (hb' : ∀ x, c' (algebraMap C' T' x) = algebraMap V' S' (b' x))
    (fU : U →ₐ[R] U') (fV : V →ₐ[R] V') (fT : S →ₐ[R] S')
    (hU : B →ₐ[R] B') (hV : C →ₐ[R] C') (hT : T →ₐ[R] T')
    (fu : ∀ x, fT (algebraMap U S x) = algebraMap U' S' (fU x))
    (fv : ∀ x, fT (algebraMap V S x) = algebraMap V' S' (fV x))
    (hu : ∀ x, hT (algebraMap B T x) = algebraMap B' T' (hU x))
    (hv : ∀ x, hT (algebraMap C T x) = algebraMap C' T' (hV x))
    (left : ∀ x, a' (hU x) = fU (a x)) (right : ∀ x, b' (hV x) = fV (b x))
    (both : ∀ x, c' (hT x) = fT (c x)) (w : (curveCech R B C T).homology) :
    (transportPureCover a' b' c' ha' hb').homologyMap PUnit.unit PUnit.unit
      (traceScalarHomologyOfMaps R' hU hV hT hu hv w) =
    traceScalarHomologyOfMaps R' fU fV fT fu fv
      ((transportPureCover a b c ha hb).homologyMap PUnit.unit PUnit.unit w) := by
  apply (curveCechForms R' U' V' S').injective
  simp only [traceScalarHomologyOfMaps,traceScalarHomology,PrimitiveCover.homologyMap,
    LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  generalize curveCechForms R B C T w = v
  induction v using Submodule.Quotient.induction_on with
  | _ z =>
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    change ((pdPull a' (traceScalarDifferentialOfMap R' hU z.val.1.1),
      pdPull b' (traceScalarDifferentialOfMap R' hV z.val.1.2)),c' (hT z.val.2) - 0) =
      ((traceScalarDifferentialOfMap R' fU (pdPull a z.val.1.1),
        traceScalarDifferentialOfMap R' fV (pdPull b z.val.1.2)),fT (c z.val.2 - 0))
    rw [sub_zero,sub_zero,both,transport_double_differential_map a a' hU fU left,
      transport_double_differential_map b b' hV fV right]
end

theorem transport_double_lift_matrix_map {R R' A A' B B' C C' : Type u}
    [CommRing R] [CommRing R'] [Algebra R R']
    [AddCommGroup A] [AddCommGroup A'] [AddCommGroup B] [AddCommGroup B']
    [AddCommGroup C] [AddCommGroup C']
    [Module R A] [Module R B] [Module R C] [Module R' A'] [Module R' B'] [Module R' C']
    (P : (R × R) ≃ₗ[R] A) (Q : (R × R) ≃ₗ[R] B)
    (P' : (R' × R') ≃ₗ[R'] A') (Q' : (R' × R') ≃ₗ[R'] B')
    (refineMap : B ≃ₗ[R] C) (refineMap' : B' ≃ₗ[R'] C')
    (pull : A →ₗ[R] C) (pull' : A' →ₗ[R'] C')
    (i : A → A') (j : B → B') (k : C → C')
    (ip : ∀ x, i (P x) = P' (algebraMap R R' x.1,algebraMap R R' x.2))
    (jq : ∀ x, j (Q x) = Q' (algebraMap R R' x.1,algebraMap R R' x.2))
    (refines : ∀ x, refineMap' (j x) = k (refineMap x))
    (pulls : ∀ x, pull' (i x) = k (pull x)) :
    (transportLiftMatrix P Q (refineMap.symm.toLinearMap.comp pull)).map (algebraMap R R') =
      transportLiftMatrix P' (Q'.trans refineMap') pull' := by
  unfold transportLiftMatrix
  refine traceTransportRowMatrix_map _ _ _ ?_
  intro x
  apply (Q'.trans refineMap').injective
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  rw [LinearEquiv.trans_apply,← jq,refines,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply,← ip,pulls]

end Q484.Crystal
