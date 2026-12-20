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
  have hz : IsUnit z := IsUnit.of_mul_eq_one_right y u
  exact ⟨hz.mul_right_cancel (h.symm.trans h'),hz.mul_right_cancel (u.trans u'.symm)⟩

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
    ∃ l r : T →ₐ[R] S,
      (∀ x, l (algebraMap B T x) = algebraMap U S (f x)) ∧
      (∀ y, r (algebraMap C T y) = algebraMap V S (k y)) ∧
      (∀ v, l (algebraMap W.CoordinateRing T v) - r (algebraMap W.CoordinateRing T v) ∈ I.map (algebraMap R S)) := by
  let l : T →ₐ[R] S := IsLocalization.Away.liftAlgHom d
    (f := (IsScalarTower.toAlgHom R U S).comp f) ud
  let r : T →ₐ[R] S := IsLocalization.Away.liftAlgHom e
    (f := (IsScalarTower.toAlgHom R V S).comp k) ue
  have hl (x : B) : l (algebraMap B T x) = algebraMap U S (f x) := by exact IsLocalization.Away.lift_eq d (S := T) (g := ((IsScalarTower.toAlgHom R U S).comp f).toRingHom) ud x
  have hr (x : C) : r (algebraMap C T x) = algebraMap V S (k x) := by exact IsLocalization.Away.lift_eq e (S := T) (g := ((IsScalarTower.toAlgHom R V S).comp k).toRingHom) ue x
  let π := Ideal.Quotient.mk (I.map (algebraMap R S))
  have h₁ := congrArg (π.comp r.toRingHom) ct
  have h₂ := congrArg (π.comp r.toRingHom) cz
  simp only [map_mul,map_one,RingHom.comp_apply,
    AlgHom.coe_toRingHom,IsScalarTower.algebraMap_apply (pdInfinityRing W) C T,hr] at h₁ h₂
  obtain ⟨ex,ey⟩ := transport_power_overlap_eq hc.1 hc.2 h₁ h₂
  refine ⟨l,r,hl,hr,?_⟩
  let q := Ideal.Quotient.mkₐ R (I.map (algebraMap R S))
  have eq : q.comp (l.comp (IsScalarTower.toAlgHom R W.CoordinateRing T)) =
      q.comp (r.comp (IsScalarTower.toAlgHom R W.CoordinateRing T)) := by
    apply trace_transport_u_ext W
    · change π (l (algebraMap W.CoordinateRing T (traceFrobX W))) = _
      rw [IsScalarTower.algebraMap_apply W.CoordinateRing B T,hl]
      exact ex
    · change π (l (algebraMap W.CoordinateRing T (traceFrobY W))) = _
      rw [IsScalarTower.algebraMap_apply W.CoordinateRing B T,hl]
      exact ey
  intro v
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun eq v)
#print axioms transport_power_common_coords
end
end Q484.Crystal
