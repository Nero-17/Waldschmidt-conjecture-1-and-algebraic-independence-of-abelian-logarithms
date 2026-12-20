import Q484.CrystalFull.TransportPowerKillCoords
import Q484.CrystalFull.TransportPowerKillCommon
import Q484.Crystal.TraceTransportOverlapLocalization
namespace Q484.Crystal
noncomputable section
universe u
variable {R U V S : Type u} [CommRing R] [CommRing U] [CommRing V] [CommRing S]
  [Algebra R U] [Algebra R V] [Algebra R S]
  [Algebra U S] [Algebra V S] [IsScalarTower R U S] [IsScalarTower R V S]
set_option maxHeartbeats 5000000
theorem transport_power_reference {I : Ideal R} (g : DividedPowers I) (m : R) (hm : I = Ideal.span {m})
    {p n : ℕ} (hp : p.Prime) (hn : (p:R)^n = 0)
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (f : W.CoordinateRing →ₐ[R] U) (k : pdInfinityRing W →ₐ[R] V)
    (hc : let π := Ideal.Quotient.mk (I.map (algebraMap R S))
          let x := fun v => π (algebraMap U S (f v))
          let t := fun v => π (algebraMap V S (k v))
          t (traceFrobT W) = x (traceFrobX W) * t (traceFrobZ W) ∧
          x (traceFrobY W) * t (traceFrobZ W) = 1) :
    letI := traceTransportOverlapAlgebra W
    letI := trace_transport_overlap_tower W
    ∃ w : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
        U V S PUnit.{u+1} PUnit.{u+1} (ULift.{u} Bool),
      w.realized g (p^n) ∧ w.left.f PUnit.unit = f ∧ w.right.f PUnit.unit = k := by
  letI := traceTransportOverlapAlgebra W
  letI := trace_transport_overlap_tower W
  letI := trace_transport_overlap_localization W
  obtain ⟨δ,_⟩ := principalPD_exists g m hm (algebraMap R S) rfl
  have nil := (trace_transport_pd_level S hp hn δ).2
  have h : algebraMap U S (f (traceFrobY W)) * algebraMap V S (k (traceFrobZ W)) - 1 ∈
      I.map (algebraMap R S) := by
    apply Ideal.Quotient.eq.mp
    rw [map_mul,map_one]
    exact hc.2
  have un := (nil _ h).isUnit_add_left_of_commute (isUnit_one : IsUnit (1:S)) (Commute.all _ _)
  first | rw [add_comm,sub_add_cancel] at un | rw [sub_add_cancel] at un
  obtain ⟨l,r,hl,hr,eq⟩ := transport_power_common_coords (T:=pdAffineIntersection W)
    g m hm hp hn W (traceFrobY W) f k (traceFrobY W) (traceFrobZ W)
    (trace_transport_overlap_coordinates W).1 (trace_transport_overlap_coordinates W).2
    (isUnit_of_mul_isUnit_left un) (isUnit_of_mul_isUnit_right un) hc
  exact transport_power_common g m hm hp hn W (traceFrobY W) f k l r hl hr
    (eq (traceFrobX W)) (eq (traceFrobY W))
#print axioms transport_power_reference
end
end Q484.Crystal
