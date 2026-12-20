import Q484.AddChange.Restriction
namespace Q484.HeightFull
open Q484.AddChange NumberField
theorem orbitRealizations (F : Type) [Field F] [NumberField F] :
    ∃ (K : FinitePlace F → Type) (_ : ∀ v, NormedField (K v)) (_ : ∀ v, IsUltrametricDist (K v))
      (_ : ∀ v, CharZero (K v)) (σ : ∀ v, F →+* K v), ∀ v x, ‖σ v x‖ = v x := by
  choose K hK hu hA σ hs using fun v : FinitePlace F => finiteRealization F v
  refine ⟨K,hK,hu,?_,fun v => (σ v).toRingHom,hs⟩
  intro v
  constructor
  intro m n h
  apply (Nat.cast_injective (R := F))
  apply (σ v).injective
  rwa [map_natCast,map_natCast]
#print axioms orbitRealizations
end Q484.HeightFull

