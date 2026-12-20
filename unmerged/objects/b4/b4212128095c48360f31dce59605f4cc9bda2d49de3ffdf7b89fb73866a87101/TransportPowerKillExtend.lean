import Q484.CrystalFull.TransportPowerKillCommon
namespace Q484.Crystal
noncomputable section
universe u
variable {R B C T U V S : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
  [CommRing U] [CommRing V] [CommRing S] [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra R U] [Algebra R V] [Algebra R S]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  [Algebra U S] [Algebra V S] [IsScalarTower R U S] [IsScalarTower R V S]


theorem transport_power_open_extend (I : Ideal S) (nil : ∀ x ∈ I, IsNilpotent x)
    (d : B) [IsLocalization.Away d T] (f : B →ₐ[R] S) (φ : T →+* S ⧸ I)
    (h : ∀ x, Ideal.Quotient.mk I (f x) = φ (algebraMap B T x)) :
    ∃ l : T →ₐ[R] S, (∀ x, l (algebraMap B T x) = f x) ∧
      ∀ z, Ideal.Quotient.mk I (l z) = φ z := by
  have hu : IsUnit (Ideal.Quotient.mk I (f d)) := by
    rw [h]
    exact (show IsUnit (algebraMap B T d) from IsLocalization.Away.algebraMap_isUnit d).map φ
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (↑hu.unit⁻¹ : S ⧸ I)
  have he : f d * w - 1 ∈ I := by
    apply Ideal.Quotient.eq.mp
    rw [map_mul, hw, map_one]
    exact hu.unit.val_inv
  have ht := (nil _ he).isUnit_add_left_of_commute (isUnit_one : IsUnit (1:S)) (Commute.all _ _)
  rw [add_comm,sub_add_cancel] at ht
  let l : T →ₐ[R] S := IsLocalization.Away.liftAlgHom d (f := f) (isUnit_of_mul_isUnit_left ht)
  have hl (x : B) : l (algebraMap B T x) = f x := by simp [l]
  have eq : (Ideal.Quotient.mk I).comp l.toRingHom = φ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    exact RingHom.ext (fun x => (congrArg (Ideal.Quotient.mk I) (hl x)).trans (h x))
  exact ⟨l,hl,DFunLike.congr_fun eq⟩

set_option maxHeartbeats 5000000
theorem transport_power_common_open {I : Ideal R} (g : DividedPowers I) (m : R) (hm : I = Ideal.span {m})
    {p n : ℕ} (hp : p.Prime) (hn : (p:R)^n = 0)
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    [Algebra W.CoordinateRing T] [IsScalarTower R W.CoordinateRing T]
    (den : W.CoordinateRing) [IsLocalization.Away den T]
    (f : B →ₐ[R] U) (k : C →ₐ[R] V)
    (d : B) (e : C) [IsLocalization.Away d T] [IsLocalization.Away e T]
    (φ : T →+* S ⧸ I.map (algebraMap R S))
    (hf : ∀ x, Ideal.Quotient.mk (I.map (algebraMap R S)) (algebraMap U S (f x)) = φ (algebraMap B T x))
    (hk : ∀ x, Ideal.Quotient.mk (I.map (algebraMap R S)) (algebraMap V S (k x)) = φ (algebraMap C T x)) :
    ∃ b : PrimitiveCover R B C T U V S PUnit.{u+1} PUnit.{u+1} (ULift.{u} Bool),
      b.realized g (p^n) ∧ b.left.f PUnit.unit = f ∧ b.right.f PUnit.unit = k := by

  obtain ⟨δ,_⟩ := principalPD_exists g m hm (algebraMap R S) rfl
  obtain ⟨_,nil⟩ := trace_transport_pd_level S hp hn δ
  obtain ⟨l,hl,el⟩ := transport_power_open_extend _ nil d ((IsScalarTower.toAlgHom R U S).comp f) φ hf
  obtain ⟨r,hr,er⟩ := transport_power_open_extend _ nil e ((IsScalarTower.toAlgHom R V S).comp k) φ hk
  exact transport_power_common g m hm hp hn W den f k l r hl hr
    (Ideal.Quotient.eq.mp ((el _).trans (er _).symm))
    (Ideal.Quotient.eq.mp ((el _).trans (er _).symm))
#print axioms transport_power_common_open
end
end Q484.Crystal
