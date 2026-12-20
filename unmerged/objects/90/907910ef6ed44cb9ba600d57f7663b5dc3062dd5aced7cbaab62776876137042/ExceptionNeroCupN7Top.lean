import Q484.CrystalFull.TransportTraceClass

namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R B C T : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  {U V S : Type u} [CommRing U] [CommRing V] [CommRing S]
  [Algebra R U] [Algebra R V] [Algebra R S] [Algebra U S] [Algebra V S]
  [IsScalarTower R U S] [IsScalarTower R V S]
  {L M J : Type*}
  (P : TraceCechBasis R B C T) (δ : Derivation R T T)
  (Q : PrimitiveCover R U V S B C T L M J) (i : L) (j : M)
  (ω₀ : Ω[B⁄R]) (v₀ : Ω[C⁄R]) (ω : Ω[U⁄R]) (v : Ω[V⁄R])

noncomputable def cupN7Top : S →ₗ[R] R :=
  P.transportResidue.comp ((δ.liftKaehlerDifferential.restrictScalars R).comp
    ((Q.both.pull (Q.l i)).comp
      ((LinearMap.toSpanSingleton S (Ω[S⁄R]) (KaehlerDifferential.map R R U S ω)).restrictScalars R)))

include j v in
theorem cupN7_boundary
    (ex : ∀ t, P.transportResidue (δ t) = 0)
    (left : Function.Surjective fun b : B => b • ω₀)
    (right : Function.Surjective fun c : C => c • v₀)
    (glue : KaehlerDifferential.map R R U S ω = KaehlerDifferential.map R R V S v)
    (glue₀ : KaehlerDifferential.map R R B T ω₀ = KaehlerDifferential.map R R C T v₀)
    (normal : δ.liftKaehlerDifferential (KaehlerDifferential.map R R B T ω₀) = 1)
    (b : U) (c : V) :
    cupN7Top P δ Q i ω (algebraMap U S b - algebraMap V S c) = 0 := by
  let w := KaehlerDifferential.map R R B T ω₀
  let w₁ := KaehlerDifferential.map R R U S ω
  let H := δ.liftKaehlerDifferential
  obtain ⟨a,ha⟩ := left (Q.left.pull i (b • ω))
  obtain ⟨d,hd⟩ := right (Q.right.pull j (c • v))
  have el : Q.both.pull (Q.l i) (algebraMap U S b • w₁) = algebraMap B T a • w := by
    have e := Q.lp i (b • ω)
    change a • ω₀ = _ at ha
    rw [← ha,map_smul (KaehlerDifferential.map R R U S) b,
      map_smul (KaehlerDifferential.map R R B T) a,← algebraMap_smul S b,← algebraMap_smul T a] at e
    exact e
  have er : Q.both.pull (Q.r j) (algebraMap V S c • w₁) = algebraMap C T d • w := by
    have e := Q.rp j (c • v)
    change d • v₀ = _ at hd
    rw [← hd,map_smul (KaehlerDifferential.map R R V S) c,
      map_smul (KaehlerDifferential.map R R C T) d,← algebraMap_smul S c,← algebraMap_smul T d,← glue,← glue₀] at e
    exact e
  have p := Q.both.dI (Q.l i) (Q.r j) (algebraMap V S c • w₁)
  rw [er] at p

  change P.transportResidue (H (Q.both.pull (Q.l i)
    ((algebraMap U S b - algebraMap V S c) • w₁))) = 0
  have hn : H w = 1 := normal
  have hb : P.transportResidue (algebraMap B T a - algebraMap C T d) = 0 :=
    P.transport_residue_boundary (a,d)
  have hh : Q.both.pull (Q.l i) (algebraMap V S c • w₁) =
      algebraMap C T d • w - D R T (Q.both.integral (Q.l i) (Q.r j) (algebraMap V S c • w₁)) := by
    rw [p]
    abel
  rw [sub_smul,map_sub (Q.both.pull (Q.l i)),el,hh,map_sub H,map_sub H,
    map_smul H,map_smul H,hn,smul_eq_mul,smul_eq_mul,mul_one,mul_one,
    sub_sub_eq_add_sub,add_sub_right_comm,map_add,hb,zero_add]
  unfold H
  rw [δ.liftKaehlerDifferential_comp_D,ex]

end Q484.Crystal




