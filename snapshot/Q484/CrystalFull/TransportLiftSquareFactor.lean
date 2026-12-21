import Q484.CrystalFull.TransportLiftSquareLevel
namespace Q484.Crystal
variable {R U V : Type*} [CommRing R] [CommRing U] [CommRing V] [Algebra R U] [Algebra R V]

theorem transport_level_factor (I : Ideal R) (a : U →ₐ[R] V)
    (sur : Function.Surjective a) (ker : RingHom.ker a.toRingHom ≤ I.map (algebraMap R U)) :
    ∃ g : V →+* (U ⧸ I.map (algebraMap R U)),
      ∀ x, g (a x) = Ideal.Quotient.mk (I.map (algebraMap R U)) x := by
  let J := I.map (algebraMap R U)
  let e := RingHom.quotientKerEquivOfSurjective
    (show Function.Surjective a.toRingHom from sur)
  let g := Ideal.Quotient.lift (RingHom.ker a.toRingHom) (Ideal.Quotient.mk J)
    (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr (ker h))
  refine ⟨g.comp e.symm.toRingHom,fun x => ?_⟩
  change g (e.symm (e (Ideal.Quotient.mk (RingHom.ker a.toRingHom) x))) = _
  rw [e.symm_apply_apply]
  rfl

theorem transport_level_compatible {S B k : Type*} [CommRing S] [CommRing B] [CommRing k]
    (p n : ℕ) (ι : S →+* B) (δ : S →+* k)
    (sur : Function.Surjective δ) (ker : RingHom.ker δ = Ideal.span {(p:S)}) :
    let J := Ideal.span {(p:B)}
    let R := B ⧸ J^(n+1)
    let T := B ⧸ J
    ∃ i : Algebra k T, letI := i
      ∃ j : Algebra R T, letI := j
        IsScalarTower B R T ∧ Function.Surjective (algebraMap R T) ∧
        RingHom.ker (algebraMap R T) = Ideal.span {(p:R)} ∧
        (∀ z, algebraMap R T z = 0 → IsNilpotent z) ∧ (p:R)^(n+1) = 0 ∧
        (∀ x, algebraMap R T (Ideal.Quotient.mk (J^(n+1)) x) = Ideal.Quotient.mk J x) ∧
        (∀ z, algebraMap k T (δ z) = algebraMap R T (Ideal.Quotient.mk (J^(n+1)) (ι z))) := by
  obtain ⟨i,hi⟩ := transport_level_residue p ι δ sur ker
  obtain ⟨j,t,h,s,e,f,g⟩ := transport_level_projection B p n
  exact ⟨i,j,t,s,e,f,g,h,fun z => (hi z).trans (h (ι z)).symm⟩
#print axioms transport_level_factor
#print axioms transport_level_compatible
end Q484.Crystal
