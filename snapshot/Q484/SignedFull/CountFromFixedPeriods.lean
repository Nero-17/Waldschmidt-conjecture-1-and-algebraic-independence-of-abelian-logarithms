import Q484.HeightFull.RankArchGeneratedSize
import Q484.HeightFull.TowerDivision
namespace Q484.Signed.Direct
open Q484.Height Q484.HeightFull
open scoped Classical
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency true
theorem countFromFixedPeriods {L D K : Type} [Field L] [Field D] [Countable D]
    [Algebra L D] [Algebra.IsAlgebraic L D] [IsAlgClosed D] [Algebra D ℂ]
    [Field K] [IsAlgClosed K] (σ : L →+* K) (W : WeierstrassCurve.Affine L)
    (exp : ℂ →+ ((W.baseChange D).baseChange ℂ).Point) (Λ : ℤ × ℤ →+ ℂ)
    (onto : Function.Surjective exp) (inj : Function.Injective Λ)
    (ker : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v) (n : ℕ) (hn : 0 < n) :
    Nat.card {a : (WeierstrassCurve.map W σ).toAffine.Point // n • a = 0} = n^2 := by
  letI : Algebra L K := σ.toAlgebra
  let f : D →ₐ[L] K := IsAlgClosed.lift
  have h := torsionCountOfPeriods (L:=D) W exp Λ onto inj ker n hn.ne'
  have a := complexTorsion_card_of_basis n (periodBasis exp Λ onto inj ker n hn.ne') hn.ne'
  have eq : WeierstrassCurve.map (W.baseChange D) f.toRingHom = WeierstrassCurve.map W σ := by
    ext1 <;> exact f.commutes _
  rw [← eq]
  exact rankArchGeneratedSize (W.baseChange D) f.toRingHom (algebraMap D ℂ) hn h a
#print axioms countFromFixedPeriods
theorem countFromArchPeriods {L K : Type} [Field L] [Countable L] [Algebra L ℂ]
    [Field K] [IsAlgClosed K] (σ : L →+* K) (W : WeierstrassCurve.Affine L)
    (periods : ∃ (exp : ℂ →+ (W.baseChange ℂ).Point) (Λ : ℤ × ℤ →+ ℂ),
      Function.Surjective exp ∧ Function.Injective Λ ∧ ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
    (n : ℕ) (hn : 0 < n) :
    Nat.card {a : (WeierstrassCurve.map W σ).toAffine.Point // n • a = 0} = n^2 := by
  let f : AlgebraicClosure L →ₐ[L] ℂ := IsAlgClosed.lift
  letI : Algebra (AlgebraicClosure L) ℂ := f.toRingHom.toAlgebra
  have eq : (W.baseChange (AlgebraicClosure L)).baseChange ℂ = W.baseChange ℂ := by
    ext1 <;> exact f.commutes _
  rw [← eq] at periods
  letI : Countable (AlgebraicClosure L) := by
    let r := fun P : Polynomial L => (P.aroots (AlgebraicClosure L)).toFinset
    have h : Function.Surjective (fun t : Σ P : Polynomial L, ↥(r P) => t.2.val) := by
      intro a
      have ha : IsIntegral L a := Algebra.IsIntegral.isIntegral a
      refine ⟨⟨minpoly L a, a, ?_⟩, rfl⟩
      simp only [r, Multiset.mem_toFinset, Polynomial.mem_aroots]
      exact ⟨minpoly.ne_zero ha, minpoly.aeval L a⟩
    exact h.countable
  obtain ⟨exp, Λ, onto, inj, ker⟩ := periods
  exact countFromFixedPeriods (D:=AlgebraicClosure L) σ W exp Λ onto inj ker n hn
#print axioms countFromArchPeriods
end Q484.Signed.Direct
