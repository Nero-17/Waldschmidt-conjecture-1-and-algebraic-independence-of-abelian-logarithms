import Q484.CrystalFull.TransportSourceOverlap
namespace Q484.Crystal
universe u
variable {k K : Type u} [CommRing k] [CommRing K] [Algebra k K]
set_option maxHeartbeats 1400000

theorem transport_open_read_heq (W V : WeierstrassCurve.Affine k) (h : W = V)
    (i : W.CoordinateRing →ₐ[k] K) (j : pdInfinityRing W →ₐ[k] K)
    (i' : V.CoordinateRing →ₐ[k] K) (j' : pdInfinityRing V →ₐ[k] K)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hx : i (traceFrobX W) = i' (traceFrobX V))
    (hy : i (traceFrobY W) = i' (traceFrobY V))
    (ht : j (traceFrobT W) = j' (traceFrobT V))
    (hz : j (traceFrobZ W) = j' (traceFrobZ V))
    (b : pdInfinityRing W) (e d : W.CoordinateRing)
    (B : pdInfinityRing V) (E D : V.CoordinateRing)
    (hb : j b = j' B) (he : i e = i' E) (hd : i d = i' D) :
    HEq b B ∧ HEq e E ∧ HEq d D := by
  subst V
  have hu : i = i' := trace_transport_u_ext W _ _ hx hy
  have hv : j = j' := trace_infinity_ext W _ _ ht hz
  subst i'
  subst j'
  exact ⟨heq_of_eq (hj hb),heq_of_eq (hi he),heq_of_eq (hi hd)⟩

theorem transport_open_read_extension {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R k] [Algebra S k]
    (W : WeierstrassCurve.Affine R) (V : WeierstrassCurve.Affine S)
    (h : W.map (algebraMap R k) = V.map (algebraMap S k))
    (i : (W.map (algebraMap R k)).CoordinateRing →ₐ[k] K)
    (j : pdInfinityRing (W.map (algebraMap R k)) →ₐ[k] K)
    (i' : (V.map (algebraMap S k)).CoordinateRing →ₐ[k] K)
    (j' : pdInfinityRing (V.map (algebraMap S k)) →ₐ[k] K)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hx : i (traceFrobX (W.map (algebraMap R k))) = i' (traceFrobX (V.map (algebraMap S k))))
    (hy : i (traceFrobY (W.map (algebraMap R k))) = i' (traceFrobY (V.map (algebraMap S k))))
    (ht : j (traceFrobT (W.map (algebraMap R k))) = j' (traceFrobT (V.map (algebraMap S k))))
    (hz : j (traceFrobZ (W.map (algebraMap R k))) = j' (traceFrobZ (V.map (algebraMap S k))))
    (b : pdInfinityRing W) (e d : W.CoordinateRing)
    (B : pdInfinityRing V) (E D : V.CoordinateRing)
    (hb : j ((traceCurveExtension W k).infinity b) = j' ((traceCurveExtension V k).infinity B))
    (he : i ((traceCurveExtension W k).affine e) = i' ((traceCurveExtension V k).affine E))
    (hd : i ((traceCurveExtension W k).affine d) = i' ((traceCurveExtension V k).affine D)) :
    HEq ((traceCurveExtension W k).infinity b) ((traceCurveExtension V k).infinity B) ∧
    HEq ((traceCurveExtension W k).affine e) ((traceCurveExtension V k).affine E) ∧
    HEq ((traceCurveExtension W k).affine d) ((traceCurveExtension V k).affine D) :=
  transport_open_read_heq _ _ h i j i' j' hi hj hx hy ht hz _ _ _ _ _ _ hb he hd

#print axioms transport_open_read_extension
end Q484.Crystal
