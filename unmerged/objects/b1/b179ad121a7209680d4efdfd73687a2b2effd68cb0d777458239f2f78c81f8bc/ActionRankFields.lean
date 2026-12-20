import Q484.HeightFull.UntwistRoots
import Q484.HeightFull.TwistPrincipalUnit
import Q484.Division.MarkedPlace

namespace Q484.HeightFull
open Q484.Height Q484.Division IsDedekindDomain
open scoped NumberField
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 6000
local notation "Kbar" => AlgebraicClosure ℚ

theorem actionRankFields (prime : ℕ) [Fact prime.Prime]
    (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [IsUltrametricDist Cp]
    [NormedAlgebra ℚ_[prime] Cp] (embK : Kbar →+* Cp) :
    ∃ (L : IntermediateField ℚ Kbar) (_ : NumberField L) (_ : Algebra L ℂ)
      (_ : IsGalois L Kbar) (_ : Kbar →ₐ[L] ℂ),
      (∃ y : L, y^2 = -1) ∧
      (∀ x : Kbar, x ^ twistOrder prime = 1 → ∃ y : L, algebraMap L Kbar y = x) ∧
      markedPlace (embK.comp (algebraMap L Kbar)) ≠ ⊥ ∧
      (markedPlace (embK.comp (algebraMap L Kbar))).IsMaximal ∧
      (markedPlace (embK.comp (algebraMap L Kbar))).LiesOver (Ideal.span {(prime : ℤ)}) := by
  let j : Kbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨i,_,hi⟩ := untwist_root j.toRingHom 4 (by decide) Complex.I
    (by rw [show 4 = 2*2 by decide, pow_mul, Complex.I_sq]; norm_num)
  obtain ⟨L,fin,_,_,mem,roots⟩ := Q484.Mixed.exists_normal_roots ℚ
    (fun _ : Unit => i) _ (twistOrder_pos prime) (⊥ : IntermediateField ℚ Kbar)
  letI : NumberField L := NumberField.of_module_finite ℚ L
  letI : Algebra L ℂ := (j.toRingHom.comp (algebraMap L Kbar)).toAlgebra
  let τK : Kbar →ₐ[L] ℂ := ⟨j.toRingHom, fun _ => rfl⟩
  letI : Normal L Kbar := normal_iff.mpr fun x =>
    ⟨(Algebra.IsAlgebraic.isAlgebraic (R := L) x).isIntegral, IsAlgClosed.splits _⟩
  have hn : ‖(prime : Cp)‖ = (prime : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[prime] Cp) prime, norm_algebraMap', Padic.norm_p]
  have hp : prime.Prime := Fact.out
  refine ⟨L,inferInstance,inferInstance,inferInstance,τK,⟨⟨i,mem ()⟩,?_⟩,?_,
    markedPlace_ne_bot _ hp hn,markedPlace_isMaximal _ hp hn,markedPlace_liesOver _ hp hn⟩
  · apply (algebraMap L Kbar).injective
    rw [map_pow,map_neg,map_one]
    apply j.toRingHom.injective
    change j.toRingHom ((i : Kbar)^2) = _
    rw [map_pow,hi,Complex.I_sq,map_neg,map_one]
  · intro x hx
    have hnz : x ≠ 0 := by
      rintro rfl
      rw [zero_pow (twistOrder_pos prime).ne'] at hx
      exact zero_ne_one hx
    obtain ⟨u,hu⟩ := roots (Units.mk0 x hnz) (Units.ext (by simpa using hx))
    exact ⟨u,congrArg Units.val hu⟩

#print axioms actionRankFields
end Q484.HeightFull
