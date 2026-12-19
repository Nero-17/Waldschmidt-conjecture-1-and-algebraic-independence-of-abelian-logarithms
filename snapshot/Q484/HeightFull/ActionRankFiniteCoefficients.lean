import Q484.HeightFull.ActionRankLimitBase

namespace Q484.HeightFull
open NumberField Filter
open scoped Classical

/-- A single localization for all coefficients of a finite diagram. Every
integer polynomial identity is reflected there, also after further localization. -/
theorem actionRankFiniteCoefficients {K : Type} [Field K] [NumberField K]
    {ι : Type} [Finite ι] (i : actionRankIndex K) (x : ι → K) :
    ∃ j : actionRankIndex K, i ≤ j ∧ ∃ y : ι → actionRankRing j,
      (∀ a, actionRankIn j (y a) = x a) ∧
      ∀ k : actionRankIndex K, ∀ h : j ≤ k, ∀ p q : MvPolynomial ι ℤ,
        MvPolynomial.eval₂ (Int.castRingHom (actionRankRing k))
          (fun a => actionRankTransition h (y a)) p =
        MvPolynomial.eval₂ (Int.castRingHom (actionRankRing k))
          (fun a => actionRankTransition h (y a)) q ↔
        MvPolynomial.eval₂ (Int.castRingHom K) x p =
        MvPolynomial.eval₂ (Int.castRingHom K) x q := by
  have reps : ∀ᶠ j : actionRankIndex K in atTop, ∀ a,
      ∃ z : actionRankRing j, actionRankIn j z = x a :=
    eventually_all.mpr fun a => actionRankEventualRep (x a)
  obtain ⟨j, hj, rep⟩ := ((eventually_ge_atTop i).and reps).exists
  choose y hy using rep
  refine ⟨j, hj, y, hy, ?_⟩
  intro k h p q
  have maps : (actionRankIn k).comp
      (MvPolynomial.eval₂Hom (Int.castRingHom (actionRankRing k))
        (fun a => actionRankTransition h (y a))) =
      MvPolynomial.eval₂Hom (Int.castRingHom K) x := by
    ext a
    all_goals simp [actionRankIn_transition_apply, hy]
  have ev (r : MvPolynomial ι ℤ) :
      actionRankIn k (MvPolynomial.eval₂ (Int.castRingHom (actionRankRing k))
        (fun a => actionRankTransition h (y a)) r) =
      MvPolynomial.eval₂ (Int.castRingHom K) x r :=
    DFunLike.congr_fun maps r
  rw [← ev p, ← ev q, (actionRankIn_injective k).eq_iff]

#print axioms actionRankFiniteCoefficients
end Q484.HeightFull
