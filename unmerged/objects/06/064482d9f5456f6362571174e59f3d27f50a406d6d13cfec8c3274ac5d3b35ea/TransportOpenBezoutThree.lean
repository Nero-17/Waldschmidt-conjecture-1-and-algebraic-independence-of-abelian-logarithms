import Q484.CrystalFull.TransportOpenBezoutDescend
namespace Q484.Crystal
universe u
variable {O k M K : Type u} [CommRing O] [Field k] [Field M] [Field K]
  [Algebra O M] [Algebra k K]
set_option maxHeartbeats 2400000
theorem transport_open_descend_three (A : Subring O) [Algebra A k]
    (W : WeierstrassCurve.Affine A)
    (u : W.CoordinateRing →ₐ[A] M) (v : pdInfinityRing W →ₐ[A] M)
    (i : (W.map (algebraMap A k)).CoordinateRing →ₐ[k] K)
    (j : pdInfinityRing (W.map (algebraMap A k)) →ₐ[k] K)
    (R S : Subalgebra O M) (f : R →+* K) (g : S →+* K)
    (hf : ∀ r : A, f (algebraMap O R (r:O)) = algebraMap k K (algebraMap A k r))
    (hg : ∀ r : A, g (algebraMap O S (r:O)) = algebraMap k K (algebraMap A k r))
    (x y : R) (t z : S)
    (hx : u (traceFrobX W) = (x:M)) (hy : u (traceFrobY W) = (y:M))
    (ht : v (traceFrobT W) = (t:M)) (hz : v (traceFrobZ W) = (z:M))
    (fx : f x = i (traceFrobX (W.map (algebraMap A k))))
    (fy : f y = i (traceFrobY (W.map (algebraMap A k))))
    (gt : g t = j (traceFrobT (W.map (algebraMap A k))))
    (gz : g z = j (traceFrobZ (W.map (algebraMap A k))))
    (b : pdInfinityRing W) (e d : W.CoordinateRing) (B : S) (E D : R)
    (hb : v b = (B:M)) (he : u e = (E:M)) (hd : u d = (D:M)) :
    j ((traceCurveExtension W k).infinity b) = g B ∧
    i ((traceCurveExtension W k).affine e) = f E ∧
    i ((traceCurveExtension W k).affine d) = f D := by
  let P := traceCurveExtension W k
  have a := transport_open_descend A W.polynomial u P.affine i R f hf x y hx hy
    (fx.trans (congrArg i P.x.symm)) (fy.trans (congrArg i P.y.symm))
  have c := transport_open_descend A (pdInfinityPolynomial W) v P.infinity j S g hg t z ht hz
    (gt.trans (congrArg j P.t.symm)) (gz.trans (congrArg j P.z.symm))
  exact ⟨(c B b hb.symm).symm,(a E e he.symm).symm,(a D d hd.symm).symm⟩
#print axioms transport_open_descend_three
end Q484.Crystal
