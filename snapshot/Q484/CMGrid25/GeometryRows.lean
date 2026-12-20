import Q484.CMGrid25.GeometryKummer

namespace Q484.JointCrystal
open Q484.Geometry Q484.Height WeierstrassCurve.Affine Filter

def cmIntegralRows (I E R : Type*) [DecidableEq I] [AddCommGroup E]
    [CommRing R] [Module R E] : AddSubgroup ((I → E) →+ E) where
  carrier := { f | ∀ i : I, ∃ r : R, ∀ z : E, f (Pi.single i z) = r • z }
  zero_mem' := fun _ => ⟨0, fun z => by simp⟩
  add_mem' := by
    intro f g hf hg i
    obtain ⟨r, hr⟩ := hf i
    obtain ⟨s, hs⟩ := hg i
    exact ⟨r + s, fun z => by rw [AddMonoidHom.add_apply, hr, hs, add_smul]⟩
  neg_mem' := by
    intro f hf i
    obtain ⟨r, hr⟩ := hf i
    exact ⟨-r, fun z => by rw [AddMonoidHom.neg_apply, hr, neg_smul]⟩

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L] [Algebra K L]
  [DecidableEq K] [DecidableEq L] (W : WeierstrassCurve.Affine K)
local notation "El" => Point (W.baseChange L)

/-- Each coordinate of the geometric quasi-projection must act through the
integral order. Injectivity of its embedding already detects zero coefficients. -/
theorem cm_bertrand_rows (P : I → W.Point) (tower : Nat.Primes → ℕ → I → El)
    (start : ∀ l j, l.val • tower l 0 j = weierstrassBasePoint W L (P j))
    (step : ∀ m k i, m.val • tower m (k+1) i = tower m k i)
    (H : AddSubgroup (I → El))
    {C : Type*} [Field C] [CharZero C]
    {A : Type} [AddCommGroup A] [Module C (TensorProduct ℤ ℚ A)]
    (receive : El →+ A)
    (indep : LinearIndependent C (fun i => Q484.Rank.rationalTensor A
      (receive (weierstrassBasePoint W L (P i)))))
    (multiple : ∃ m : ℕ, 0 < m ∧ m • (fun i => weierstrassBasePoint W L (P i)) ∈ H)
    (div : ∀ n : ℕ, 0 < n → Function.Surjective (fun z : El => n • z))
    {R : Type*} [CommRing R] [Module R El]
    (embed : R →+* C) (hinj : Function.Injective embed)
    (compat : ∀ (r : R) (z : El), Q484.Rank.rationalTensor A (receive (r • z)) =
      embed r • Q484.Rank.rationalTensor A (receive z))
    (complement : H ≠ ⊤ → ∃ (D : AddSubgroup (I → El)) (n : ℕ)
      (u : (I → El) →+ (H × D)), 0 < n ∧
      (∀ (a : H) (b : D), u ((a : I → El) + (b : I → El)) = n • (a,b)) ∧
      ∀ i j : I, ∃ r : R, ∀ z : El, (((detectorProjection i).comp H.subtype).comp
        ((AddMonoidHom.fst H D).comp u)) (Pi.single j z) = r • z)
    (relative : letI : TopologicalSpace El := ⊥
                ∃ V : Set (adelicTate I El), IsOpen V ∧
                  ((adelicKummerMap W L P tower start step).range : Set (adelicTate I El)) =
                    V ∩ {x | ∀ l n, x.val l n ∈ H}) :
    ∀ᶠ l : Nat.Primes in Filter.cofinite,
      ∀ basis : killedBy l.val El ≃+ (ZMod l.val × ZMod l.val),
      Function.Surjective (weierstrassKummer W L l.val basis P (tower l 0) (start l)) := by
  refine cm_bertrand_kummer W P tower start step H receive indep multiple div
    (cmIntegralRows I El R) ?_ ?_ ?_ relative
  · intro i j
    refine ⟨if i = j then 1 else 0, fun z => ?_⟩
    change (Pi.single j z : I → El) i = _
    by_cases he : i = j <;> simp [Pi.single_apply, he]
  · intro f hf i
    obtain ⟨r, hr⟩ := hf i
    refine ⟨embed r, fun z => by rw [hr, compat], ?_⟩
    intro h z
    have hzero : r = 0 := hinj (h.trans (map_zero embed).symm)
    rw [hr, hzero, zero_smul]
  · intro h
    obtain ⟨D, n, u, hn, hu, rows⟩ := complement h
    exact ⟨D, n, u, hn, hu, rows⟩

end Q484.JointCrystal
