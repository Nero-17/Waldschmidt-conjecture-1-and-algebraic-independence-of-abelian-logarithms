import Q484.Crystal.ExceptionNeroRealizationSourceRepresentation
import Q484.Crystal.ExceptionNeroRealizationSourceAvailable
import Q484.MixedSlots.ThreeShiftIntertwine

namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots Q484.Height Q484.JointCrystal Q484.CrystalFull MvPolynomial Filter
open WeierstrassCurve.Affine
attribute [local instance] weierstrassAction primeFact
open scoped Classical
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency true
variable {I J : Type} [DecidableEq I] [Fintype I] [Fintype J] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)
    (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)

theorem sourceActual (hB : ∀ a, (B a).det ≠ 0) (den : ℕ) (hden : 0 < den)
    (D : Matrix (Fin d) (Fin d) (MvPolynomial (I × Fin 5) ℤ))
    (h : ∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (D i j) = den • sourceT w first e B i j)
    {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ] [Normal K L]
    {W : Option I → WeierstrassCurve.Affine K} (b : ∀ i, CurveBetti (W i) L)
    {E : I × Fin 4 → WeierstrassCurve.Affine K} (c : ∀ a, CurveBetti (E a) L)
    (q : ∀ a : I × Fin 4, Point ((W (some a.1)).baseChange L) →+ Point ((E a).baseChange L))
    (hq : ∀ a (γ : L ≃ₐ[K] L) x, q a (γ • x) = γ • q a x)
    (m : I × Fin 4 → ℕ) (hm : ∀ a, 0 < m a) :
    ∃ bound : ℕ, ∀ (N : ℕ) [NeZero N] (M : Type) [Field M] [Algebra K M] [Algebra M L]
      [IsScalarTower K M L] [Normal K M],
      (∀ γ : L ≃ₐ[K] L, γ.restrictNormal M = 1 →
        ∀ a, ∀ x : killedBy N (Point ((E a).baseChange L)), γ • x.val = x.val) →
      ∃ U : (M ≃ₐ[K] M) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ,
      (∀ γ : L ≃ₐ[K] L, (U (γ.restrictNormal M)).val =
        physical w first (fun a => (c a).finiteMatrix N (NeZero.ne N) γ) e) ∧
      ∀ (p : Nat.Primes) (hd : p.val ∣ N), bound ≤ p.val → GoodPlace b p →
        (∀ a, threeBettiMatrix (b (some a.1)) (c a) p.val p.property.ne_zero (q a) =
          (m a : ZMod p.val) • (B a).map (fun t => (t.num : ZMod p.val) / t.den)) →
        ∀ u : I × Fin 5 → ℤ, ∃ γ : M ≃ₐ[K] M,
          (D.map (eval u)).map (Int.castRingHom (ZMod p.val)) =
            (den : ZMod p.val) • (threeShiftMatrix U hd γ).val := by
  have big : ∀ᶠ l : ℕ in atTop, ∀ a, m a < l :=
    eventually_all.mpr fun a => eventually_gt_atTop _
  obtain ⟨bound,hbound⟩ := eventually_atTop.1
    ((sourceClear w first e B den D h).and
      ((sourceInverse B hB).and ((sourceDen B hden).and big)))
  refine ⟨bound,?_⟩
  intro N nz M _ _ _ _ _ fixed
  obtain ⟨U,hU⟩ := sourceRepresentation w first c N M fixed e
  refine ⟨U,hU,?_⟩
  intro p hd le hp hR u
  obtain ⟨clear,inv,_,large⟩ := hbound p.val le
  obtain ⟨γ,_,hγ⟩ := many_simultaneous b p hp
    (fun i => fiveShears (fun t => (u (i,t) : ZMod p.val))) (fun _ => fiveShears_det _)
  refine ⟨γ.restrictNormal M,?_⟩
  rw [clear u, sourceReduce w first c N M e U hU p.property.ne_zero hd γ]
  apply congrArg (fun A => (den : ZMod p.val) • physical w first A e)
  funext a
  have ha := three_finite_intertwine (b (some a.1)) (c a) p.val p.property.ne_zero
    (q a) (hq a) (m a) (fun he => (Nat.not_le.mpr (large a)) (Nat.le_of_dvd (hm a) he))
    _ (hR a) γ
  have hs := (reducedPair_matrix b p (some a.1) γ).symm.trans (hγ a.1)
  rw [hs] at ha
  rw [← ha, Matrix.mul_assoc, inv a, Matrix.mul_one]

end Q484.Crystal.NeroFirstCopy
