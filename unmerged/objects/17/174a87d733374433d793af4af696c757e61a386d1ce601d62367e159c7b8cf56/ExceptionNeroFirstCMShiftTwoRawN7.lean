import Q484.Crystal.ExceptionNeroFirstCMShiftLocalN7
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency true
theorem firstCMShiftTwoRawN7 {R B C T H : Type} [CommRing R]
    [CommRing B] [CommRing C] [CommRing T]
    [Algebra R B] [Algebra R C] [Algebra R T]
    [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
    [AddCommGroup H] [Module R H]
    {L M J : Type} (F : PrimitiveCover R B C T B C T L M J) (i : L) (j : M)
    (U : Module.End R H) :
    let Y := kahlerChartSquare R B C T
    ∀ (c : H ≃ₗ[R] Y.H1) (b : (R × R) ≃ₗ[R] H)
      (z₀ z₁ : LinearMap.ker Y.next),
    firstPDMk Y z₀ = c (b (1,0)) → firstPDMk Y z₁ = c (b (0,1)) →
    c (U (b (1,0))) = firstPDMk Y (F.cycles i j z₀) →
    c (U (b (0,1))) = firstPDMk Y (F.cycles i j z₁) →
    ∀ z : LinearMap.ker Y.next,
      c (U (c.symm (firstPDMk Y z))) = firstPDMk Y (F.cycles i j z) := by
  intro Y c b z₀ z₁ h₀ h₁ e₀ e₁ z
  let G : Module.End R Y.H1 := F.classes i j
  have act : ∀ x : R × R, c (U (b x)) = G (c (b x)) := by
    have a : c (U (b (1,0))) = G (c (b (1,0))) := by
      rw [← h₀]
      exact e₀
    have d : c (U (b (0,1))) = G (c (b (0,1))) := by
      rw [← h₁]
      exact e₁
    intro x
    have hx : x = x.1 • ((1,0) : R × R) + x.2 • ((0,1) : R × R) := by
      ext <;> simp
    rw [hx]
    simp only [map_add,map_smul,a,d]
  have e := act (b.symm (c.symm (firstPDMk Y z)))
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at e
  exact e
#print axioms firstCMShiftTwoRawN7
end Q484.Crystal.NeroFirstCopy
