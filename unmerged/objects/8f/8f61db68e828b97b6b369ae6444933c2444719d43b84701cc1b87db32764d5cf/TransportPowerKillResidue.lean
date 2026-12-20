import Q484.CrystalFull.TransportPowerKillCoords
namespace Q484.Crystal
universe u
set_option maxHeartbeats 4000000
variable {R : Type u} [CommRing R] {I : Ideal R}
    {W A : WeierstrassCurve.Affine R} [W.IsElliptic] [A.IsElliptic]
theorem transport_power_chart_residue {p r : ℕ}
    {X Y Z U V : Type u} [CommRing X] [CommRing Y] [CommRing Z] [CommRing U] [CommRing V]
    [Algebra R X] [Algebra R Y] [Algebra R U] [Algebra R V] [Algebra R Z]
    [Algebra X Z] [Algebra Y Z] [IsScalarTower R X Z] [IsScalarTower R Y Z]
    [Algebra A.CoordinateRing X] [Algebra (pdInfinityRing A) Y]
    [Algebra W.CoordinateRing U] [Algebra (pdInfinityRing W) V]
    (f : U →ₐ[R] X) (k : V →ₐ[R] Y)
    (ct : algebraMap Y Z (algebraMap (pdInfinityRing A) Y (traceFrobT A)) =
      algebraMap X Z (algebraMap A.CoordinateRing X (traceFrobX A)) *
      algebraMap Y Z (algebraMap (pdInfinityRing A) Y (traceFrobZ A)))
    (cz : algebraMap X Z (algebraMap A.CoordinateRing X (traceFrobY A)) *
      algebraMap Y Z (algebraMap (pdInfinityRing A) Y (traceFrobZ A)) = 1)
    (h₀l : let π := Ideal.Quotient.mk (I.map (algebraMap R X))
      π (f (algebraMap W.CoordinateRing U (traceFrobX W))) = π ((algebraMap A.CoordinateRing X (traceFrobX A))^(p^r)) ∧
      π (f (algebraMap W.CoordinateRing U (traceFrobY W))) = π ((algebraMap A.CoordinateRing X (traceFrobY A))^(p^r)))
    (h₀r : let π := Ideal.Quotient.mk (I.map (algebraMap R Y))
      π (k (algebraMap (pdInfinityRing W) V (traceFrobT W))) = π ((algebraMap (pdInfinityRing A) Y (traceFrobT A))^(p^r)) ∧
      π (k (algebraMap (pdInfinityRing W) V (traceFrobZ W))) = π ((algebraMap (pdInfinityRing A) Y (traceFrobZ A))^(p^r)))

    : let π := Ideal.Quotient.mk (I.map (algebraMap R Z))
      let x := fun v => π (algebraMap X Z (f (algebraMap W.CoordinateRing U v)))
      let t := fun v => π (algebraMap Y Z (k (algebraMap (pdInfinityRing W) V v)))
      t (traceFrobT W) = x (traceFrobX W) * t (traceFrobZ W) ∧
      x (traceFrobY W) * t (traceFrobZ W) = 1 := by
  have lu : (I.map (algebraMap R X)).map (algebraMap X Z) ≤ I.map (algebraMap R Z) := by
    rw [Ideal.map_map,← IsScalarTower.algebraMap_eq R X Z]
  have lv : (I.map (algebraMap R Y)).map (algebraMap Y Z) ≤ I.map (algebraMap R Z) := by
    rw [Ideal.map_map,← IsScalarTower.algebraMap_eq R Y Z]
  dsimp only
  rw [trace_transport_overlap_power lu _ _ _ h₀l.1,trace_transport_overlap_power lu _ _ _ h₀l.2,
    trace_transport_overlap_power lv _ _ _ h₀r.1,trace_transport_overlap_power lv _ _ _ h₀r.2,
    ct]
  constructor
  · rw [mul_pow,map_mul]
  · rw [← map_mul,← mul_pow,cz,one_pow,map_one]
#print axioms transport_power_chart_residue
end Q484.Crystal
