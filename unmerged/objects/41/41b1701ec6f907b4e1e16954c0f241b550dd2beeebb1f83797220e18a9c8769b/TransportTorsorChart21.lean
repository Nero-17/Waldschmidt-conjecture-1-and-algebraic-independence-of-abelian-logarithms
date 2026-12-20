import Q484.CrystalFull.TransportTorsorGrid21
import Q484.Crystal.KahlerPrimitive

namespace Q484.Crystal
open KaehlerDifferential
universe u

theorem torsorChartCell21 {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A]
    [CommRing B] [Algebra R S] [Algebra R B] {J : Type u}
    (E : PrimitiveSystem R B S J) (ω : Ω[B⁄R])
    (ρ : A →+* S) (old new h k : A) (i j i' j' : J) (s t s' t' : S)
    (ho : ρ old = -E.integral i j ω - s + t)
    (hn : ρ new = -E.integral i' j' ω - s' + t')
    (hh : ρ h = E.integral i i' ω + s - s')
    (hk : ρ k = E.integral j j' ω + t - t') :
    torsorCell21 ρ old new h k := by
  exact ⟨J, fun a b => E.integral a b ω, fun a b c => E.triangle a b c ω,
    i,j,i',j',s,t,s',t',ho,hn,hh,hk⟩

theorem torsorCell21.reverse {S A : Type u} [CommRing S] [CommRing A]
    {ρ : A →+* S} {old new h k : A} (e : torsorCell21 ρ (-old) (-new) k h) :
    torsorCell21 ρ old new h k := by
  obtain ⟨J,F,add,l,r,l',r',s,t,s',t',ho,hn,hh,hk⟩ := e
  have flip (a b : J) : F a b + F b a = 0 := by
    have hz := add a a a
    have he := add a b a
    linear_combination -hz - he
  rw [map_neg] at ho hn
  refine ⟨J,F,add,r,l,r',l',t,s,t',s',?_,?_,hk,hh⟩
  · linear_combination -ho + flip l r
  · linear_combination -hn + flip l' r'

#print axioms torsorChartCell21
#print axioms torsorCell21.reverse
end Q484.Crystal

