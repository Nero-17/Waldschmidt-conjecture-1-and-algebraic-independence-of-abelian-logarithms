import Q484.Height.PureTorsion
import Q484.HeightComplex.PoleTorus
import Q484.HeightFull.GridPhysicalValues
namespace Q484.Height
open MarkedUnit MarkedProjection WeierstrassCurve.Affine
variable {B Z F R I : Type} [AddCommGroup B] [AddCommGroup Z] [Field F]
  {J : I → Type} {T : ∀ i, J i → Type} [∀ i j, AddCommGroup (T i j)]
  (π : ∀ i j, T i j →+ B) (κ : ∀ i j, (π i j).ker ≃+ Additive Fˣ)
  (S : ∀ i j, B → T i j) (hs : ∀ i j b, π i j (S i j b) = b)
  (lift : ∀ i j, Z →+ T i j) (r : R) (z a : Z) (Y : Bool → Fin 2 → B)
  (i : I) (j : J i) (u : Additive Fˣ)
  (ha : lift i j a = ((κ i j).symm u).val)
include ha in
theorem rankArchTorusAxis :
    hpMarkedTor π κ S hs (fun k l => lift k l) r (z+a) Y (.inl i) j =
    hpMarkedTor π κ S hs (fun k l => lift k l) r z Y (.inl i) j * (u.toMul : F) := by
  change (markedCoordinate (π i j) (κ i j) (S i j) (hs i j) (lift i j (z+a)) : F) = (markedCoordinate (π i j) (κ i j) (S i j) (hs i j) (lift i j z) : F) * (u.toMul : F)
  rw [map_add,ha]
  apply congrArg (fun v : Fˣ => (v : F)) (show
    markedCoordinate (π i j) (κ i j) (S i j) (hs i j)
      (lift i j z + ((κ i j).symm u).val) =
    markedCoordinate (π i j) (κ i j) (S i j) (hs i j) (lift i j z) * u.toMul from ?_)
  unfold markedCoordinate
  apply Additive.ofMul.injective
  change κ i j _ = κ i j _ + u
  conv_rhs => rhs; rw [← (κ i j).apply_symm_apply u]
  rw [← map_add]
  apply congrArg (κ i j)
  apply Subtype.ext
  change lift i j z + ((κ i j).symm u).val - S i j (π i j (lift i j z + ((κ i j).symm u).val)) = (lift i j z - S i j (π i j (lift i j z))) + ((κ i j).symm u).val
  have h : π i j ((κ i j).symm u).val = 0 := ((κ i j).symm u).property
  rw [map_add,h,add_zero]
  abel

include ha in
theorem rankArchTorusAxisParameter {K : Type} [Field K] [Algebra K F] [DecidableEq F]
    (W : WeierstrassCurve.Affine K) (P : Point (W.baseChange F)) :
    gridParameter W P * hpMarkedTor π κ S hs (fun k l => lift k l) r (z+a) Y (.inl i) j =
    gridParameter W P * hpMarkedTor π κ S hs (fun k l => lift k l) r z Y (.inl i) j *
      (u.toMul : F) := by
  rw [rankArchTorusAxis π κ S hs lift r z a Y i j u ha, mul_assoc]
#print axioms rankArchTorusAxisParameter
end Q484.Height

namespace Q484.Height
theorem rankArchAxisLift {G H X D C T B F : Type} [AddCommGroup G] [AddCommGroup H]
    [AddCommGroup X] [AddCommGroup D] [AddCommGroup T] [AddCommGroup B] [Field F]
    {N : ℕ} (tower : G →+ H) (inc : (C → Additive Fˣ) →+ H) (proj : H →+ X)
    (onto : Function.Surjective (torsionProjection N tower))
    (zero : ∀ v, proj (inc v) = 0)
    (base : killedBy N X ≃+ D) (root : killedBy N (Additive Fˣ) ≃+ ZMod N)
    (basis : killedBy N G ≃+ D × (C → ZMod N))
    (betti : ∀ z, (basis z).1 = base (torsionProjection N proj (torsionProjection N tower z)))
    (ktor : ∀ z w, torsionProjection N tower z = torsionProjection N inc w →
      (basis z).2 = coordinateKilledBy N C root w)
    (p : T →+ B) (ker : p.ker ≃+ Additive Fˣ) (f : H →+ T) (j : C)
    (axis : ∀ v, f (inc v) = (ker.symm (v j)).val) (b : C → ZMod N) :
    f (tower (basis.symm (0,b)).val) = (ker.symm (root.symm (b j)).val).val := by
  let w := (coordinateKilledBy N C root).symm b
  obtain ⟨z,hz⟩ := onto (torsionProjection N inc w)
  have eq : basis z = (0,b) := by
    apply Prod.ext
    · have h : torsionProjection N proj (torsionProjection N inc w) = 0 :=
        Subtype.ext (zero w.val)
      rw [betti,hz,h,map_zero]
    · rw [ktor z w hz]
      exact (coordinateKilledBy N C root).apply_symm_apply b
  rw [← eq, AddEquiv.symm_apply_apply]
  have he : tower z.val = inc w.val := congrArg Subtype.val hz
  rw [he]
  exact axis w.val
#print axioms rankArchAxisLift
end Q484.Height
