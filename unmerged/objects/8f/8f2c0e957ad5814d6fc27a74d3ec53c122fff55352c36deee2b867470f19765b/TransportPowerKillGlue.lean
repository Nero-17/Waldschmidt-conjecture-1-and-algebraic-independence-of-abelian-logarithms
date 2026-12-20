import Q484.CrystalFull.TransportPowerKillPure
import Q484.CrystalFull.TransportPowerKillLocal
namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R B C T U V S : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
  [CommRing U] [CommRing V] [CommRing S] [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra R U] [Algebra R V] [Algebra R S]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  [Algebra U S] [Algebra V S] [IsScalarTower R U S] [IsScalarTower R V S]


theorem transport_power_glue {I : Ideal R} (g : DividedPowers I) {N : ℕ}
    (f : B →ₐ[R] U) (k : C →ₐ[R] V)
    {J : Type u} (E : PrimitiveSystem R T S J) (l r : J)
    (hl : ∀ x, E.f l (algebraMap B T x) = algebraMap U S (f x))
    (hr : ∀ y, E.f r (algebraMap C T y) = algebraMap V S (k y))
    (d : DividedPowers (I.map (algebraMap R S)))
    (pos : 0 < N) (hs : (N:S) = 0) (pd : g.IsDPMorphism d (algebraMap R S))
    (Q : TraceChartSystem E _ d pos hs) :
    ∃ b : PrimitiveCover R B C T U V S PUnit.{u+1} PUnit.{u+1} J,
      b.realized g N ∧ b.left.f PUnit.unit = f ∧ b.right.f PUnit.unit = k := by
  have he (i : J) : E.pull i = pdPull (E.f i) := by
    apply LinearMap.ext
    intro w
    refine kahler_add_ext (E.pull i) (pdPull (E.f i)) ?_ w
    intro x y
    rw [Q.pair,Q.ef,pdPull_smul,pdPull_D]
  have diag (i : J) (x : Ω[T⁄R]) : E.integral i i x = 0 :=
    add_left_cancel ((E.triangle i i i x).symm.trans (add_zero _).symm)
  let b : PrimitiveCover R B C T U V S PUnit.{u+1} PUnit.{u+1} J :=
    { left := transportPureSystem f
      right := transportPureSystem k
      both := E
      l := fun _ => l
      r := fun _ => r
      lf := fun _ => hl
      rf := fun _ => hr
      lp := fun _ x => by rw [he]; exact transport_pure_pull f (E.f l) hl x
      rp := fun _ x => by rw [he]; exact transport_pure_pull k (E.f r) hr x
      li := fun _ _ x => (diag l _).trans (map_zero _).symm
      ri := fun _ _ x => (diag r _).trans (map_zero _).symm }
  exact ⟨b,⟨fun _ x y => (pdPull_smul f x _).trans (by rw [pdPull_D]; rfl),
    fun _ x y => (pdPull_smul k x _).trans (by rw [pdPull_D]; rfl),
    _,d,pos,hs,rfl,pd,⟨Q⟩⟩,rfl,rfl⟩
#print axioms transport_power_glue
end Q484.Crystal
