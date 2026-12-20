import Q484.CrystalFull.TransportTorsorJointOpen30
namespace Q484.Crystal.NeroFirstCopy
open MvPolynomial
set_option maxHeartbeats 3500000

theorem firstTorsorNatural31 {k κ A : Type*} [Field k] [Field κ] [Algebra k κ] [CommRing A] [Algebra κ A]
    (Y Z : WeierstrassCurve.Affine κ)
    (b : pdInfinityRing Y) (e d : Y.CoordinateRing)
    (b' : pdInfinityRing Z) (e' d' : Z.CoordinateRing)
    (v : Fin 4 → MvPolynomial (Fin 2) k)
    (h : firstFourEval25 Y b e d (fun i => map (algebraMap k κ) (v i)))
    (h' : firstFourEval25 Z b' e' d' (fun i => map (algebraMap k κ) (v i)))
    (f : Y.CoordinateRing →ₐ[κ] A) (g : Z.CoordinateRing →ₐ[κ] A)
    (s : pdInfinityRing Y →ₐ[κ] A) (t : pdInfinityRing Z →ₐ[κ] A)
    {B C : Type*} [CommRing B] [CommRing C]
    (l : B →+* Y.CoordinateRing) (r : B →+* Z.CoordinateRing)
    (m : C →+* pdInfinityRing Y) (n : C →+* pdInfinityRing Z)
    (aff : f.toRingHom.comp l = g.toRingHom.comp r)
    (inf : s.toRingHom.comp m = t.toRingHom.comp n)
    (x y : B) (u w : C)
    (lx : l x = traceFrobX Y) (rx : r x = traceFrobX Z)
    (ly : l y = traceFrobY Y) (ry : r y = traceFrobY Z)
    (mu : m u = traceFrobT Y) (nu : n u = traceFrobT Z)
    (mw : m w = traceFrobZ Y) (nw : n w = traceFrobZ Z) :
    s b = t b' ∧ f d = g d' ∧
    ∀ (T : Type*) [CommRing T] (j : A →+* T),
      IsUnit (j (f (traceFrobY Y * e))) →
      j (f e) = j (g e') ∧
      ∀ u w : T, j (f e) * u = 1 → j (g e') * w = 1 → u = w := by
  refine firstJointOpen30 Y Z b e d b' e' d' v h h' f.toRingHom g.toRingHom
    s.toRingHom t.toRingHom ?_ ?_ ?_ ?_ ?_ ?_
  · intro a
    exact (f.commutes _).trans (g.commutes _).symm
  · intro a
    exact (s.commutes _).trans (t.commutes _).symm
  · rw [← lx, ← rx]
    exact DFunLike.congr_fun aff x
  · rw [← ly, ← ry]
    exact DFunLike.congr_fun aff y
  · rw [← mu, ← nu]
    exact DFunLike.congr_fun inf u
  · rw [← mw, ← nw]
    exact DFunLike.congr_fun inf w
#print axioms firstTorsorNatural31
theorem firstTorsorCommonFiber31 {k κ K : Type*} [Field k] [Field κ] [Algebra k κ]
    [Field K] [Algebra κ K] (Y : WeierstrassCurve.Affine κ)
    (i : Y.CoordinateRing →ₐ[κ] K) (j : pdInfinityRing Y →ₐ[κ] K)
    (b b' : pdInfinityRing Y) (e d e' d' : Y.CoordinateRing)
    (v : Fin 4 → MvPolynomial (Fin 2) k)
    (h : firstFourEval25 Y b e d (fun a => map (algebraMap k κ) (v a)))
    (h' : firstFourEval25 Y b' e' d' (fun a => map (algebraMap k κ) (v a))) :
    j b = j b' ∧ i d = i d' ∧
    ∀ (T : Type*) [CommRing T] (l : K →+* T), IsUnit (l (i (traceFrobY Y * e))) →
      l (i e) = l (i e') ∧ ∀ u w : T, l (i e) * u = 1 → l (i e') * w = 1 → u = w := by
  exact firstTorsorNatural31 Y Y b e d b' e' d' v h h' i i j j
    (RingHom.id _) (RingHom.id _) (RingHom.id _) (RingHom.id _) rfl rfl
    (traceFrobX Y) (traceFrobY Y) (traceFrobT Y) (traceFrobZ Y)
    rfl rfl rfl rfl rfl rfl rfl rfl
#print axioms firstTorsorCommonFiber31
end Q484.Crystal.NeroFirstCopy
