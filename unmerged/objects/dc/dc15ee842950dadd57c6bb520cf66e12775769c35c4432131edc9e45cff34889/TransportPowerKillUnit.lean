import Q484.CrystalFull.TransportPowerKillPure
import Q484.Crystal.TraceTransportFrobSpec
namespace Q484.Crystal
open MvPolynomial
universe u
variable {R B C U X : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing U]
  [CommRing X] [Algebra R B] [Algebra R C] [Algebra R U] [Algebra R X]
  [Algebra B U] [Algebra C X] [IsScalarTower R B U] [IsScalarTower R C X]
set_option maxHeartbeats 1800000

theorem transport_power_frob_unit {p r : ℕ} [Fact p.Prime] (I : Ideal R) (hp : (p:R) ∈ I)
    (nil : ∀ a ∈ I.map (algebraMap R X), IsNilpotent a)
    (f : B →ₐ[R] C) (a : Fin 2 → C) (b : Fin 2 → B)
    (hf : ∀ i, f (b i) - (a i)^(p^r) ∈ I.map (algebraMap R C))
    (d : C) (e : B) (unit : IsUnit (algebraMap C X d))
    (P Q : MvPolynomial (Fin 2) R)
    (h : ∀ j, Q.coeff j - (P.coeff j)^(p^r) ∈ I)
    (hd : eval₂ (algebraMap R C) a P = d)
    (he : eval₂ (algebraMap R B) b Q = e) :
    IsUnit (algebraMap C X (f e)) := by
  have push {z : C} (hz : z ∈ I.map (algebraMap R C)) :
      algebraMap C X z ∈ I.map (algebraMap R X) := by
    rw [IsScalarTower.algebraMap_eq R C X,← Ideal.map_map]
    exact Ideal.mem_map_of_mem _ hz
  have ev : f (eval₂ (algebraMap R B) b Q) = eval₂ (algebraMap R C) (f ∘ b) Q := by
    have eq : f.toRingHom.comp (eval₂Hom (algebraMap R B) b) =
        eval₂Hom (algebraMap R C) (f ∘ b) := by ext <;> simp [f.commutes]
    exact DFunLike.congr_fun eq Q
  have ho : ∀ j, (1 : MvPolynomial (Fin 2) R).coeff j -
      ((1 : MvPolynomial (Fin 2) R).coeff j)^(p^r) ∈ I := by
    intro j
    by_cases hj : j = 0
    · simp [hj]
    · simp [coeff_one,hj,Ne.symm hj,zero_pow (pow_ne_zero r (Fact.out : p.Prime).ne_zero)]
  have hq := transport_power_kill_mod_fraction (r:=r) I hp a (f ∘ b) P 1 Q 1 h ho hf d (f e)
    (by simp [hd]) (by simp [← ev,he]) (by simp)
  have hn := nil _ (push (Ideal.Quotient.eq.mp hq))
  rw [map_sub,map_pow] at hn
  have hu := hn.isUnit_add_left_of_commute
    (unit.pow (p^r)) (Commute.all _ _)
  rw [add_sub_cancel] at hu
  exact hu
#print axioms transport_power_frob_unit
end Q484.Crystal
