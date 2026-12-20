import Q484.HeightFull.ActionRankFields
namespace Q484.HeightFull

theorem actionRankEmbedding (Cp : Type) [Field Cp] [CharZero Cp] [IsAlgClosed Cp] :
    Nonempty (AlgebraicClosure ℚ →+* Cp) :=
  ⟨(IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] Cp).toRingHom⟩

theorem actionRankLocalMap (prime : ℕ) [Fact prime.Prime] (Cp : Type)
    [NontriviallyNormedField Cp] [NormedAlgebra ℚ_[prime] Cp] :
    ∃ localMap : ℚ_[prime] →+* Cp, localMap = algebraMap ℚ_[prime] Cp ∧
      ∀ x, ‖localMap x‖ = ‖x‖ :=
  ⟨algebraMap ℚ_[prime] Cp, rfl, fun x => norm_algebraMap' Cp x⟩

#print axioms actionRankEmbedding
#print axioms actionRankLocalMap
end Q484.HeightFull
