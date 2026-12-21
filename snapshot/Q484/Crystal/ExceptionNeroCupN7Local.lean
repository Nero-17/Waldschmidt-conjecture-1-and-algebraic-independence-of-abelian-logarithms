import Q484.Crystal.ExceptionNeroCupN7Units

namespace Q484.Crystal.NeroFirstCopy
open KaehlerDifferential
universe u
variable {R B C T : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]

theorem cupN7_chart (δ : Derivation R T T) (ω : Ω[B⁄R])
    (gen : Function.Surjective (fun b : B => b • ω))
    (norm : δ.liftKaehlerDifferential (KaehlerDifferential.map R R B T ω) = 1)
    (a b : B) :
    ∃ l : B, algebraMap B T b * δ (algebraMap B T a) = algebraMap B T l := by
  obtain ⟨c,hc⟩ := gen (D R B a)
  change c • ω = D R B a at hc
  have e := congrArg (KaehlerDifferential.map R R B T) hc
  rw [map_smul,← algebraMap_smul T c,KaehlerDifferential.map_D] at e
  have t := congrArg δ.liftKaehlerDifferential e
  rw [map_smul,norm,smul_eq_mul,mul_one,δ.liftKaehlerDifferential_comp_D] at t
  exact ⟨b*c, by rw [map_mul,t]⟩

theorem cupN7_local (P : TraceCechBasis R B C T) (δ : Derivation R T T)
    (ex : ∀ x, P.transportResidue (δ x) = 0)
    (ω : Ω[B⁄R]) (v : Ω[C⁄R])
    (left : Function.Surjective fun b : B => b • ω)
    (right : Function.Surjective fun c : C => c • v)
    (glue : KaehlerDifferential.map R R B T ω = KaehlerDifferential.map R R C T v)
    (normal : δ.liftKaehlerDifferential (KaehlerDifferential.map R R B T ω) = 1)
    {I : Ideal T} {J : Ideal R} (h : DividedPowers I) (g : DividedPowers J)
    (hg : g.IsDPMorphism h (algebraMap R T)) (nil : ∀ t ∈ I, IsNilpotent t)
    (y z r s : T) (hy : y*z = 1) (hr : r*s = 1)
    (a : Bˣ) (c : Cˣ)
    (cong : r * algebraMap C T (c : C) - y * algebraMap B T (a : B) ∈ J.map (algebraMap R T)) :
    P.transportResidue (s * δ r) = P.transportResidue (z * δ y) := by
  obtain ⟨l,hl⟩ := cupN7_chart δ ω left normal (a : B) (↑(a⁻¹) : B)
  rw [glue] at normal
  obtain ⟨m,hm⟩ := cupN7_chart δ v right normal (c : C) (↑(c⁻¹) : C)
  exact cupN7_units P δ ex h g hg nil y z
    (algebraMap B T a) (algebraMap B T (↑(a⁻¹) : B))
    (algebraMap C T c) (algebraMap C T (↑(c⁻¹) : C)) r s hy
    (by rw [← map_mul,Units.mul_inv,map_one])
    (by rw [← map_mul,Units.mul_inv,map_one]) hr l m hl hm cong

end Q484.Crystal.NeroFirstCopy
