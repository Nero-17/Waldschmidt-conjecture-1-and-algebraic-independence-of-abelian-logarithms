import Q484.Crystal.ExceptionDeuringAffineGeneratorsN7
import Q484.CrystalFull.TransportTorsorReadShared25
namespace Q484.Crystal.NeroFirstCopy
open MvPolynomial
universe u
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency true

theorem firstSharedPoly25 {O k K : Type u} [CommRing O] [Field k] [Field K]
    [Algebra O k] [Algebra k K]
    {A : Type u} [CommRing A] [Algebra O A]
    (r : A →+* K) (hc : ∀ x, r (algebraMap O A x) = algebraMap k K (algebraMap O k x))
    (x y : A) (X Y : K) (hx : r x = X) (hy : r y = Y)
    (P : MvPolynomial (Fin 2) O) :
    r (eval₂Hom (algebraMap O A) ![x,y] P) =
      eval₂Hom (algebraMap k K) ![X,Y] (MvPolynomial.map (algebraMap O k) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [hc]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,hp]
    fin_cases i <;> simp [hx,hy]

theorem firstSharedAffineEval25 {O M k K : Type u}
    [CommRing O] [Field M] [Field k] [Field K] [Algebra O M] [Algebra O K]
    [Algebra O k] [Algebra k K] [IsScalarTower O k K]
    (W : WeierstrassCurve.Affine O)
    (i : W.CoordinateRing →ₐ[O] M) (R : Subalgebra O M) (ri : i.range = R)
    (v : R →ₐ[O] K) (r : W.CoordinateRing →ₐ[O] K)
    (hx : ∀ b : R, i (traceFrobX W) = b.val → r (traceFrobX W) = v b)
    (hy : ∀ b : R, i (traceFrobY W) = b.val → r (traceFrobY W) = v b)
    (d : W.CoordinateRing) (d₀ : R) (hd : i d = d₀.val)
    (P : MvPolynomial (Fin 2) O)
    (hP : i (eval₂Hom (algebraMap O W.CoordinateRing) ![traceFrobX W,traceFrobY W] P) = d₀.val) :
    r d = eval₂Hom (algebraMap k K) ![r (traceFrobX W), r (traceFrobY W)]
      (MvPolynomial.map (algebraMap O k) P) := by
  have read := firstDeuringAffineGeneratorsN7 W i R ri v r hx hy
  rw [read d d₀ hd, ← read _ d₀ hP]
  exact firstSharedPoly25 (k:=k) r.toRingHom
    (fun x => (r.commutes x).trans (IsScalarTower.algebraMap_apply O k K x))
    _ _ _ _ rfl rfl P
#print axioms firstSharedAffineEval25

theorem firstSharedEval25 {O k K : Type u} [CommRing O] [Field k] [Field K]
    [Algebra O k] [Algebra k K] {ι : Type*} (a₀ : ι)
    (A : ι → WeierstrassCurve.Affine O) (Y : WeierstrassCurve.Affine k)
    (eq : ∀ a, (A a).map (algebraMap O k) = Y)
    (r : ∀ a, (A a).CoordinateRing →+* K) (t : ∀ a, pdInfinityRing (A a) →+* K)
    (i : Y.CoordinateRing →ₐ[k] K) (g : pdInfinityRing Y →ₐ[k] K)
    (hi : Function.Injective i) (hg : Function.Injective g)
    (hc : ∀ a x, r a (algebraMap O (A a).CoordinateRing x) = algebraMap k K (algebraMap O k x))
    (hc' : ∀ a x, t a (algebraMap O (pdInfinityRing (A a)) x) = algebraMap k K (algebraMap O k x))
    (hx : ∀ a, r a (traceFrobX (A a)) = i (traceFrobX Y))
    (hy : ∀ a, r a (traceFrobY (A a)) = i (traceFrobY Y))
    (ht : ∀ a, t a (traceFrobT (A a)) = g (traceFrobT Y))
    (hz : ∀ a, t a (traceFrobZ (A a)) = g (traceFrobZ Y))
    (b : ∀ a, pdInfinityRing (A a)) (e d : ∀ a, (A a).CoordinateRing)
    (B E D : ι → MvPolynomial (Fin 2) O)
    (hb : ∀ a, eval₂Hom (algebraMap O (pdInfinityRing (A a))) ![traceFrobT (A a),traceFrobZ (A a)] (B a) = b a)
    (he : ∀ a, eval₂Hom (algebraMap O (A a).CoordinateRing) ![traceFrobX (A a),traceFrobY (A a)] (E a) = e a)
    (hd : ∀ a, eval₂Hom (algebraMap O (A a).CoordinateRing) ![traceFrobX (A a),traceFrobY (A a)] (D a) = d a)
    (rb : ∀ a, map (algebraMap O k) (B a) = map (algebraMap O k) (B a₀))
    (re : ∀ a, map (algebraMap O k) (E a) = map (algebraMap O k) (E a₀))
    (rd : ∀ a, map (algebraMap O k) (D a) = map (algebraMap O k) (D a₀)) :
    ∃ (B : pdInfinityRing Y) (E D : Y.CoordinateRing),
      (∀ a, HEq ((traceCurveExtension (A a) k).infinity (b a)) B) ∧
      (∀ a, HEq ((traceCurveExtension (A a) k).affine (e a)) E) ∧
      (∀ a, HEq ((traceCurveExtension (A a) k).affine (d a)) D) := by
  apply firstReadCommon a₀ A Y eq r t i g hi hg hc hc' hx hy ht hz b e d
  · intro a
    rw [← hb a, ← hb a₀, firstSharedPoly25 (k:=k) (t a) (hc' a) _ _ _ _ (ht a) (hz a) (B a),
      firstSharedPoly25 (k:=k) (t a₀) (hc' a₀) _ _ _ _ (ht a₀) (hz a₀) (B a₀), rb a]
  · intro a
    rw [← he a, ← he a₀, firstSharedPoly25 (k:=k) (r a) (hc a) _ _ _ _ (hx a) (hy a) (E a),
      firstSharedPoly25 (k:=k) (r a₀) (hc a₀) _ _ _ _ (hx a₀) (hy a₀) (E a₀), re a]
  · intro a
    rw [← hd a, ← hd a₀, firstSharedPoly25 (k:=k) (r a) (hc a) _ _ _ _ (hx a) (hy a) (D a),
      firstSharedPoly25 (k:=k) (r a₀) (hc a₀) _ _ _ _ (hx a₀) (hy a₀) (D a₀), rd a]
#print axioms firstSharedEval25
end Q484.Crystal.NeroFirstCopy
