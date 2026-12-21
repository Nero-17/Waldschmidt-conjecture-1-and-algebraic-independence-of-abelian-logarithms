import Q484.Crystal.ExceptionDeuringAffineChartN7
import Q484.CrystalFull.TransportIntegralMapsRead
namespace Q484.Crystal.NeroFirstCopy

theorem firstDeuringAffineGeneratorsN7 {O M K : Type*}
    [CommRing O] [Field M] [Field K] [Algebra O M] [Algebra O K]
    (W : WeierstrassCurve.Affine O)
    (i : W.CoordinateRing →ₐ[O] M) (R : Subalgebra O M) (ri : i.range = R)
    (v : R →ₐ[O] K) (r : W.CoordinateRing →ₐ[O] K)
    (hx : ∀ b : R, i (traceFrobX W) = b.val → r (traceFrobX W) = v b)
    (hy : ∀ b : R, i (traceFrobY W) = b.val → r (traceFrobY W) = v b) :
    ∀ a (b : R), i a = b.val → r a = v b := by
  subst R
  have eq : r = v.comp i.rangeRestrict :=
    trace_transport_u_ext W _ _ (hx _ rfl) (hy _ rfl)
  intro a b h
  have e : i.rangeRestrict a = b := Subtype.ext h
  rw [eq,AlgHom.comp_apply,e]

#print axioms firstDeuringAffineGeneratorsN7

theorem firstDeuringAffineFractionsN7 {O M K U V W : Type*}
    [CommRing O] [Field M] [Field K] [Algebra O M] [Algebra O K]
    [CommRing U] [CommRing V] [CommRing W]
    (C : WeierstrassCurve.Affine O)
    (i : C.CoordinateRing →ₐ[O] M) (R : Subalgebra O M) (ri : i.range = R)
    (v : R →ₐ[O] K) (u : C.CoordinateRing →+* U) (j : U →+* M)
    (inj : Function.Injective j) (gen : ∀ a, j (u a) = i a)
    (g : U →+* V) (h : W →+* V) (readV : V →+* K)
    (hc : ∀ o, readV (g (u (algebraMap O C.CoordinateRing o))) = algebraMap O K o)
    (hx : ∀ b : R, i (traceFrobX C) = b.val → readV (g (u (traceFrobX C))) = v b)
    (hy : ∀ b : R, i (traceFrobY C) = b.val → readV (g (u (traceFrobY C))) = v b)
    (t : Fin 2 → U) (w : Fin 2 → W) (a b : Fin 2 → R)
    (unit : ∀ l, v (b l) ≠ 0)
    (generic : ∀ l, (b l).val * j (t l) = (a l).val)
    (special : ∀ l, v (b l) * readV (h (w l)) = v (a l)) :
    readV (g (t 0)) = readV (h (w 0)) ∧ readV (g (t 1)) = readV (h (w 1)) := by
  let r : C.CoordinateRing →ₐ[O] K :=
    { readV.comp (g.comp u) with commutes' := hc }
  exact firstDeuringAffineChartN7 i R ri v.toRingHom u j inj gen g h readV
    (firstDeuringAffineGeneratorsN7 C i R ri v r hx hy) t w
    (fun l => ⟨a l,b l,unit l,(mul_comm _ _).trans (generic l),
      (mul_comm _ _).trans (special l)⟩)

#print axioms firstDeuringAffineFractionsN7
end Q484.Crystal.NeroFirstCopy
