import Q484.Crystal.ExceptionDeuringAffineChartN7
import Q484.CrystalFull.TransportPlaneBase
namespace Q484.Crystal.NeroFirstCopy
open MvPolynomial
universe u
set_option maxHeartbeats 3000000

theorem firstDeuringInfinityGenerators26 {O M K : Type u}
    [CommRing O] [Field M] [Field K] [Algebra O M] [Algebra O K]
    (W : WeierstrassCurve.Affine O)
    (i : (pdInfinityRing W) →ₐ[O] M) (R : Subalgebra O M) (ri : i.range = R)
    (v : R →ₐ[O] K) (r : (pdInfinityRing W) →ₐ[O] K)
    (hx : ∀ b : R, i (traceFrobT W) = b.val → r (traceFrobT W) = v b)
    (hy : ∀ b : R, i (traceFrobZ W) = b.val → r (traceFrobZ W) = v b) :
    ∀ a (b : R), i a = b.val → r a = v b := by
  subst R
  let s := v.comp i.rangeRestrict
  have ht : r (traceFrobT W) = s (traceFrobT W) := hx _ rfl
  have hz : r (traceFrobZ W) = s (traceFrobZ W) := hy _ rfl
  have eq : r = v.comp i.rangeRestrict := by
    apply AlgHom.ext
    intro a
    obtain ⟨P,hP⟩ := transport_plane_infinity W a
    rw [← hP]
    clear hP
    change r (eval₂Hom (algebraMap O (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] P) =
      s (eval₂Hom (algebraMap O (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] P)
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p j hp =>
      simp only [map_mul,hp]
      fin_cases j <;> simp [ht,hz]
  intro a b h
  have e : i.rangeRestrict a = b := Subtype.ext h
  rw [eq,AlgHom.comp_apply,e]

#print axioms firstDeuringInfinityGenerators26

theorem firstDeuringInfinityFractions26 {O M K U V W : Type u}
    [CommRing O] [Field M] [Field K] [Algebra O M] [Algebra O K]
    [CommRing U] [CommRing V] [CommRing W]
    (C : WeierstrassCurve.Affine O)
    (i : (pdInfinityRing C) →ₐ[O] M) (R : Subalgebra O M) (ri : i.range = R)
    (v : R →ₐ[O] K) (u : (pdInfinityRing C) →+* U) (j : U →+* M)
    (inj : Function.Injective j) (gen : ∀ a, j (u a) = i a)
    (g : U →+* V) (h : W →+* V) (readV : V →+* K)
    (hc : ∀ o, readV (g (u (algebraMap O (pdInfinityRing C) o))) = algebraMap O K o)
    (hx : ∀ b : R, i (traceFrobT C) = b.val → readV (g (u (traceFrobT C))) = v b)
    (hy : ∀ b : R, i (traceFrobZ C) = b.val → readV (g (u (traceFrobZ C))) = v b)
    (t : Fin 2 → U) (w : Fin 2 → W) (a b : Fin 2 → R)
    (unit : ∀ l, v (b l) ≠ 0)
    (generic : ∀ l, (b l).val * j (t l) = (a l).val)
    (special : ∀ l, v (b l) * readV (h (w l)) = v (a l)) :
    readV (g (t 0)) = readV (h (w 0)) ∧ readV (g (t 1)) = readV (h (w 1)) := by
  let r : (pdInfinityRing C) →ₐ[O] K :=
    { readV.comp (g.comp u) with commutes' := hc }
  exact firstDeuringAffineChartN7 i R ri v.toRingHom u j inj gen g h readV
    (firstDeuringInfinityGenerators26 C i R ri v r hx hy) t w
    (fun l => ⟨a l,b l,unit l,(mul_comm _ _).trans (generic l),
      (mul_comm _ _).trans (special l)⟩)

#print axioms firstDeuringInfinityFractions26
end Q484.Crystal.NeroFirstCopy
