import Q484.CrystalFull.TransportPathHomotopy
import Q484.CrystalFull.TransportRepresentatives
import Q484.Crystal.ExceptionNeroCupN7Top

namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R B C T : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  {U V S : Type u} [CommRing U] [CommRing V] [CommRing S]
  [Algebra R U] [Algebra R V] [Algebra R S] [Algebra U S] [Algebra V S]
  [IsScalarTower R U S] [IsScalarTower R V S] (D₀ : TraceCechBasis R U V S)
  {L M J : Type*} (P : TraceCechBasis R B C T)
  (Q : PrimitiveCover R U V S B C T L M J) (i : L) (j : M)
  (ε : Derivation R S S) (δ : Derivation R T T)
local notation "l" => KaehlerDifferential.map R R B T
local notation "r" => KaehlerDifferential.map R R C T
local notation "l₁" => KaehlerDifferential.map R R U S
local notation "r₁" => KaehlerDifferential.map R R V S
set_option maxHeartbeats 5000000

theorem cupN7_raw {I : Ideal R} {g : DividedPowers I} {N : ℕ}
    (real : Q.realized g N) (ex : ∀ t, P.transportResidue (δ t) = 0)
    (span₁ : ∀ x : S, ε x • l₁ D₀.ω.val.1.1 = D R S x)
    (span : ∀ x : T, δ x • l P.ω.val.1.1 = D R T x) :
    transportRawPair P δ (Q.cycles i j D₀.ω) (Q.cycles i j D₀.η) =
      cupN7Top P δ Q i D₀.ω.val.1.1 D₀.η.val.2 := by
  obtain ⟨K,h,pos,hn,eq,pd,⟨A⟩⟩ := real.2.2
  have hc (x : T) (hx : x ∈ K) : compatiblePD R h x :=
    compatiblePD_base h pd (by rw [← eq]; exact hx)
  have reg : l₁ D₀.ω.val.1.1 - r₁ D₀.ω.val.1.2 - D R S D₀.ω.val.2 = 0 := D₀.ω.property
  rw [D₀.regular,map_zero,sub_zero] at reg
  have gen (a : Ω[S⁄R]) : ∃ b : S, b • l₁ D₀.ω.val.1.1 = a := by
    refine ⟨ε.liftKaehlerDifferential a,?_⟩
    refine kahler_add_ext (((LinearMap.toSpanSingleton S (Ω[S⁄R]) (l₁ D₀.ω.val.1.1)).comp
      ε.liftKaehlerDifferential).restrictScalars R) LinearMap.id ?_ a
    intro x y
    change ε.liftKaehlerDifferential (x • D R S y) • l₁ D₀.ω.val.1.1 = x • D R S y
    rw [map_smul,ε.liftKaehlerDifferential_comp_D,smul_eq_mul,mul_smul,span₁]
  obtain ⟨x,hx⟩ := transport_path_homotopy δ A (Q.l i) (Q.r j) hc _ gen
    (l₁ D₀.ω.val.1.1) (r₁ D₀.η.val.1.2)
  have mult (c : S) (w : Ω[S⁄R]) :
      Q.both.pull (Q.l i) (c • w) =
        Q.both.f (Q.l i) c • Q.both.pull (Q.l i) w := by
    obtain ⟨F,hF,mF⟩ := transport_path_direction (Q.both.f (Q.l i)) δ
    have read (a : Ω[S⁄R]) : δ.liftKaehlerDifferential (Q.both.pull (Q.l i) a) = F a := by
      refine kahler_add_ext ((δ.liftKaehlerDifferential.restrictScalars R).comp
        (Q.both.pull (Q.l i))) F ?_ a
      intro y z
      change δ.liftKaehlerDifferential (Q.both.pull (Q.l i) (y • D R S z)) = F (y • D R S z)
      rw [A.pair,← A.ef,map_smul δ.liftKaehlerDifferential,δ.liftKaehlerDifferential_comp_D,smul_eq_mul,hF]
    have back (a : Ω[T⁄R]) : δ.liftKaehlerDifferential a • l P.ω.val.1.1 = a := by
      refine kahler_add_ext (((LinearMap.toSpanSingleton T (Ω[T⁄R]) (l P.ω.val.1.1)).comp
        δ.liftKaehlerDifferential).restrictScalars R) LinearMap.id ?_ a
      intro y z
      change δ.liftKaehlerDifferential (y • D R T z) • l P.ω.val.1.1 = y • D R T z
      rw [map_smul,δ.liftKaehlerDifferential_comp_D,smul_eq_mul,mul_smul,span]
    rw [← back (Q.both.pull (Q.l i) (c • w)),read,mF,← read,mul_smul,back]
  change P.transportResidue
    ((Q.both.f (Q.l i) D₀.η.val.2 - Q.both.integral (Q.l i) (Q.r j) (r₁ D₀.η.val.1.2)) *
      δ.liftKaehlerDifferential (l (Q.left.pull i D₀.ω.val.1.1)) -
     (Q.both.f (Q.l i) D₀.ω.val.2 - Q.both.integral (Q.l i) (Q.r j) (r₁ D₀.ω.val.1.2)) *
      δ.liftKaehlerDifferential (r (Q.right.pull j D₀.η.val.1.2))) =
    P.transportResidue (δ.liftKaehlerDifferential (Q.both.pull (Q.l i)
      (D₀.η.val.2 • l₁ D₀.ω.val.1.1)))
  rw [D₀.regular,map_zero,← sub_eq_zero.mp reg,← Q.lp,← Q.rp,mult,
    map_smul δ.liftKaehlerDifferential,smul_eq_mul]
  apply sub_eq_zero.mp
  rw [← map_sub]
  refine Eq.trans (congrArg P.transportResidue ?_) (ex x)
  rw [hx]
  ring

end Q484.Crystal



