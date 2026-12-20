import Q484.CrystalFull.TransportPowerKillExtend
namespace Q484.Crystal
noncomputable section
universe u
variable {R B C T U V S : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
  [CommRing U] [CommRing V] [CommRing S] [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra R U] [Algebra R V] [Algebra R S]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  [Algebra U S] [Algebra V S] [IsScalarTower R U S] [IsScalarTower R V S]



theorem transport_power_overlap_eq {D : Type*} [CommRing D]
    {x y t z x' y' : D} (h : t = x*z) (u : y*z = 1)
    (h' : t = x'*z) (u' : y'*z = 1) : x = x' ∧ y = y' := by
  have hz : IsUnit z := isUnit_of_mul_eq_one_right y u
  exact ⟨hz.mul_left_cancel (h.symm.trans h'),hz.mul_left_cancel (u.trans u'.symm)⟩

set_option maxHeartbeats 5000000
theorem transport_power_common_coords {I : Ideal R} (g : DividedPowers I) (m : R) (hm : I = Ideal.span {m})
    {p n : ℕ} (hp : p.Prime) (hn : (p:R)^n = 0)
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    [Algebra W.CoordinateRing T] [IsScalarTower R W.CoordinateRing T]
    (den : W.CoordinateRing) [IsLocalization.Away den T]
    (f : B →ₐ[R] U) (k : C →ₐ[R] V)
    (d : B) (e : C) [IsLocalization.Away d T] [IsLocalization.Away e T]

    [Algebra W.CoordinateRing B] [IsScalarTower W.CoordinateRing B T]
    [Algebra (pdInfinityRing W) C] [Algebra (pdInfinityRing W) T]
    [IsScalarTower (pdInfinityRing W) C T]
    (ct : algebraMap (pdInfinityRing W) T (traceFrobT W) =
      algebraMap W.CoordinateRing T (traceFrobX W) * algebraMap (pdInfinityRing W) T (traceFrobZ W))
    (cz : algebraMap W.CoordinateRing T (traceFrobY W) * algebraMap (pdInfinityRing W) T (traceFrobZ W) = 1)
    (ud : IsUnit (algebraMap U S (f d))) (ue : IsUnit (algebraMap V S (k e)))
    (hc : let π := Ideal.Quotient.mk (I.map (algebraMap R S))
          let x := fun v => π (algebraMap U S (f (algebraMap W.CoordinateRing B v)))
          let t := fun v => π (algebraMap V S (k (algebraMap (pdInfinityRing W) C v)))
          t (traceFrobT W) = x (traceFrobX W) * t (traceFrobZ W) ∧
          x (traceFrobY W) * t (traceFrobZ W) = 1) :
    ∃ b : PrimitiveCover R B C T U V S PUnit.{u+1} PUnit.{u+1} (ULift.{u} Bool),
      b.realized g (p^n) ∧ b.left.f PUnit.unit = f ∧ b.right.f PUnit.unit = k := by


  let l : T →ₐ[R] S := IsLocalization.Away.liftAlgHom d
    (f := (IsScalarTower.toAlgHom R U S).comp f) ud
  let r : T →ₐ[R] S := IsLocalization.Away.liftAlgHom e
    (f := (IsScalarTower.toAlgHom R V S).comp k) ue
  have hl (x : B) : l (algebraMap B T x) = algebraMap U S (f x) := by simp [l]
  have hr (x : C) : r (algebraMap C T x) = algebraMap V S (k x) := by simp [r]
  let π := Ideal.Quotient.mk (I.map (algebraMap R S))
  have h₁ := congrArg (π.comp r.toRingHom) ct
  have h₂ := congrArg (π.comp r.toRingHom) cz
  simp only [map_mul,map_one,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,IsScalarTower.algebraMap_apply (pdInfinityRing W) C T,hr] at h₁ h₂
  obtain ⟨ex,ey⟩ := transport_power_overlap_eq hc.1 hc.2 h₁ h₂
  refine transport_power_common g m hm hp hn W den f k l r hl hr ?_ ?_
  · apply Ideal.Quotient.eq.mp
    rw [IsScalarTower.algebraMap_apply W.CoordinateRing B T,hl]
    rw [← IsScalarTower.algebraMap_apply W.CoordinateRing B T]
    exact ex
  · apply Ideal.Quotient.eq.mp
    rw [IsScalarTower.algebraMap_apply W.CoordinateRing B T,hl]
    rw [← IsScalarTower.algebraMap_apply W.CoordinateRing B T]
    exact ey
#print axioms transport_power_common_coords
end
end Q484.Crystal
