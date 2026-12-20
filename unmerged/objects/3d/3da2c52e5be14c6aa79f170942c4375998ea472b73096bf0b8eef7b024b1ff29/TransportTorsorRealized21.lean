import Q484.CrystalFull.TransportTorsorChange21
import Q484.CrystalFull.TransportArrowOneReal20
namespace Q484.CrystalFull
open Q484.Crystal
universe u
set_option maxHeartbeats 2200000

theorem torsorRealizedChange21 {R S T U V X Y : Type u}
    [CommRing R] [CommRing S] [CommRing T] [CommRing U] [CommRing V] [CommRing X] [CommRing Y]
    [Algebra R S] [Algebra R T] [Algebra R U] [Algebra R V] [Algebra R X] [Algebra R Y]
    [Algebra U S] [Algebra V S] [Algebra X T] [Algebra Y T]
    [IsScalarTower R U S] [IsScalarTower R V S] [IsScalarTower R X T] [IsScalarTower R Y T]
    (W : WeierstrassCurve.Affine R) [W.IsElliptic] {I : Ideal R} {g : DividedPowers I} {N : ℕ}
    {A B C D L J : Type u}
    (P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) U V S A B L)
    (Q : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) X Y T C D J)
    (hp : P.realized g N) (hq : Q.realized g N)
    (ρ : S →ₐ[R] T) (i : A) (j : B) (k : C) (l : D)
    (hi : ρ.comp (P.both.f (P.l i)) = Q.both.f (Q.l k))
    (hj : ρ.comp (P.both.f (P.r j)) = Q.both.f (Q.r l)) (v : R × R) :
    let z := ((traceTransportBasis W).vector v).val
    ρ (P.oneMap i j z).2 = (Q.oneMap k l z).2 := by
  intro z
  obtain ⟨K,d,pos,hs,hK,hd,⟨H⟩⟩ := hp.2.2
  obtain ⟨M,e,_,ht,_,he,⟨G⟩⟩ := hq.2.2
  have hρ : d.IsDPMorphism e ρ.toRingHom := by
    apply DividedPowers.IsDPMorphism.of_comp g d e (algebraMap R S) ρ.toRingHom hK hd
    rw [show ρ.toRingHom.comp (algebraMap R S) = algebraMap R T from RingHom.ext (fun x => ρ.commutes x)]
    exact he
  have h := torsorChangeAtlas21 W H G ρ hρ (P.l i) (P.r j) (Q.l k) (Q.r l) hi hj v
  rw [(torsorMixedRead21 W P.both v (P.l i) (P.r j)).2.1,
      (torsorMixedRead21 W Q.both v (Q.l k) (Q.r l)).2.1] at h
  exact h
#print axioms torsorRealizedChange21
end Q484.CrystalFull
