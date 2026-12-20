import Q484.CrystalFull.TransportPowerKillSpecial
namespace Q484.Crystal
universe u
variable {R A B U V S T : Type u} [CommRing R] [CommRing A] [CommRing B]
    [CommRing U] [CommRing V] [CommRing S] [CommRing T]
set_option maxHeartbeats 1500000

theorem transport_reference_natural [Algebra A U] [Algebra B V]
    [Algebra U S] [Algebra V T]
    (d : A) [IsLocalization.Away d U] (f : A →+* B)
    (a : U →+* V) (c : S →+* T)
    (ha : ∀ x, a (algebraMap A U x) = algebraMap B V (f x))
    (hc : ∀ x, c (algebraMap U S (algebraMap A U x)) =
      algebraMap V T (algebraMap B V (f x))) :
    ∀ x, c (algebraMap U S x) = algebraMap V T (a x) := by
  have h : c.comp (algebraMap U S) = (algebraMap V T).comp a := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    exact RingHom.ext fun x => (hc x).trans (congrArg (algebraMap V T) (ha x).symm)
  exact fun x => DFunLike.congr_fun h x

theorem transport_reference_kernel [Algebra R A] [Algebra R S] [Algebra A S] [Algebra B T]
    [IsScalarTower R A S] (I : Ideal R) (d : A) (e : B)
    [IsLocalization.Away d S] [IsLocalization.Away e T]
    (f : A →+* B) (c : S →+* T) (he : f d = e)
    (hc : ∀ x, c (algebraMap A S x) = algebraMap B T (f x))
    (ker : RingHom.ker f ≤ I.map (algebraMap R A)) :
    RingHom.ker c ≤ I.map (algebraMap R S) := by
  intro x hx
  rw [RingHom.mem_ker] at hx
  obtain ⟨⟨a,⟨_,n,rfl⟩⟩,ha⟩ := IsLocalization.surj (Submonoid.powers d) x
  change x * algebraMap A S (d^n) = algebraMap A S a at ha
  have h : algebraMap B T (f a) = algebraMap B T 0 := by
    rw [← hc,← ha,map_mul,hx,zero_mul,map_zero]
  obtain ⟨⟨_,m,rfl⟩,hm⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers e) T).mp h
  change e^m * f a = e^m * 0 at hm
  have hz : d^m * a ∈ RingHom.ker f := by
    rw [RingHom.mem_ker,map_mul,map_pow,he,hm,mul_zero]
  have hh := Ideal.mem_map_of_mem (algebraMap A S) (ker hz)
  rw [Ideal.map_map,← IsScalarTower.algebraMap_eq R A S,map_mul,← ha,map_pow,map_pow] at hh
  let π := Ideal.Quotient.mk (I.map (algebraMap R S))
  have eq : π ((algebraMap A S d)^m * (x * (algebraMap A S d)^n)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hh
  rw [map_mul,map_mul,map_pow,map_pow] at eq
  have u : IsUnit (π (algebraMap A S d)) := (IsLocalization.Away.algebraMap_isUnit d).map π
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (u.pow n).mul_right_cancel
  rw [zero_mul]
  apply (u.pow m).mul_left_cancel
  rw [mul_zero]
  exact eq
#print axioms transport_reference_kernel
#print axioms transport_reference_natural
end Q484.Crystal
