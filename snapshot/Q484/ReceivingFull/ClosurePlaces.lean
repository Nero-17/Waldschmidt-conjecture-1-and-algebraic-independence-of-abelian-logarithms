import Q484.ReceivingFull.ClosureLift
import Q484.Division.MarkedPlace
namespace Q484.ReceivingFull
open Q484.Signed Q484.Division Q484.Mixed Q484.OneEquation NumberField IsDedekindDomain
open scoped Classical
set_option maxHeartbeats 2000000

theorem closure_places {K L I : Type} [Field K] [NumberField K] [NontriviallyNormedField L]
    [CharZero L] [Algebra K L] [IsScalarTower ℚ K L] [CompleteSpace L] [IsAlgClosed L] [IsUltrametricDist L]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (F : Type) [Field F] [NumberField F] [Algebra K F] [FiniteDimensional K F]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (hw : ∀ a ∈ place, ‖algebraMap K L (a : K)‖ < 1)
    (x : I → L) (mem : ∀ i, x i ∈ closure (Set.range (IsScalarTower.toAlgHom ℚ K L)))
    (ρ : ∀ v, ↥(cmBaseClosure p (IsScalarTower.toAlgHom ℚ K L)) →+* receiveField F p place v)
    (iso : ∀ v, Isometry (ρ v))
    (base : ∀ v a, ρ v (groundMap p (IsScalarTower.toAlgHom ℚ K L) a) =
      algebraMap F (receiveField F p place v) (algebraMap K F a)) :
    let point := fun v i => ρ v ⟨x i,mem i⟩
    ∃ (σ : ↥(primesOverFinset place (𝓞 F)) → F →ₐ[K] L)
      (lift : ∀ v, receiveField F p place v →+* L),
      (∀ v, Isometry (lift v)) ∧
      (∀ v a, lift v (algebraMap F (receiveField F p place v) a) = σ v a) ∧
      (∀ v, lift v ∘ point v = x) ∧
      (∀ v z, lift v (ρ v z) = z.val) := by
  intro point
  choose lift hi hρ hb using fun v =>
    closure_lift p (IsScalarTower.toAlgHom ℚ K L) F place hw v (ρ v) (iso v) (base v)
  refine ⟨fun v => { toRingHom := (lift v).comp (algebraMap F (receiveField F p place v)),
                      commutes' := hb v },lift,hi,fun _ _ => rfl,?_,hρ⟩
  intro v
  exact funext (fun i => hρ v ⟨x i,mem i⟩)

#print axioms closure_places
end Q484.ReceivingFull
