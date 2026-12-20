import Q484.CMGrid25.ModelActualAction

namespace Q484.JointCrystal
open Q484.Geometry Q484.Height WeierstrassCurve.Affine Filter Q484.Rank
noncomputable section

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L] [Algebra K L]
  [DecidableEq K] [DecidableEq L] (W : WeierstrassCurve.Affine K)
local notation "El" => Point (W.baseChange L)

theorem cm_bertrand_divisible_action (P : I → W.Point) (tower : Nat.Primes → ℕ → I → El)
    (start : ∀ l j, l.val • tower l 0 j = weierstrassBasePoint W L (P j))
    (step : ∀ m k i, m.val • tower m (k+1) i = tower m k i)
    (H : AddSubgroup (I → El))
    {C : Type*} [Field C] [CharZero C]
    {R : Type*} [CommRing R]
    (ρ : R →+* AddMonoid.End El)
    (e : TensorProduct ℤ ℚ R ≃+* C)
    (indep : letI := cmActualPointModule ρ
             letI := cmPointAction El e
             LinearIndependent C (fun i => rationalTensor El
               (weierstrassBasePoint W L (P i))))
    (multiple : ∃ m : ℕ, 0 < m ∧ m • (fun i => weierstrassBasePoint W L (P i)) ∈ H)
    (div : ∀ n : ℕ, 0 < n → Function.Surjective (fun z : El => n • z))
    (complement : H ≠ ⊤ → ∃ (D : AddSubgroup (I → El)) (n : ℕ)
      (u : (I → El) →+ (H × D)), 0 < n ∧
      (∀ (a : H) (b : D), u ((a : I → El) + (b : I → El)) = n • (a,b)) ∧
      ∀ i j : I, ∃ r : R, ∀ z : El, (((detectorProjection i).comp H.subtype).comp
        ((AddMonoidHom.fst H D).comp u)) (Pi.single j z) = ρ r z)
    (relative : letI : TopologicalSpace El := ⊥
                ∃ V : Set (adelicTate I El), IsOpen V ∧
                  ((adelicKummerMap W L P tower start step).range : Set (adelicTate I El)) =
                    V ∩ {x | ∀ l n, x.val l n ∈ H}) :
    ∀ᶠ l : Nat.Primes in Filter.cofinite,
      ∀ basis : killedBy l.val El ≃+ (ZMod l.val × ZMod l.val),
      Function.Surjective (weierstrassKummer W L l.val basis P (tower l 0) (start l)) := by
  letI := cmActualPointModule ρ
  letI := cmPointAction El e
  refine cm_bertrand_kummer W P tower start step H (AddMonoidHom.id El) indep multiple div
    (cmIntegralRows I El R) ?_ ?_ ?_ relative
  · intro i j
    refine ⟨if i = j then 1 else 0, fun z => ?_⟩
    change (Pi.single j z : I → El) i = _
    by_cases he : i = j <;> simp [Pi.single_apply, he]
  · intro f hf i
    obtain ⟨r,hr⟩ := hf i
    refine ⟨cmPointEmbedding e r, ?_, ?_⟩
    · intro z
      rw [hr]
      exact cmPointEmbedding_smul e r z
    intro hz z
    have zero : rationalTensor R r = 0 := e.injective (hz.trans (map_zero e).symm)
    obtain ⟨n,hn,kill⟩ := (rationalTensor_eq_zero_iff r).mp zero
    have natkill : ∃ k : ℕ, 0 < k ∧ k • r = 0 := by
      cases n with
      | ofNat k =>
        refine ⟨k,Nat.pos_of_ne_zero (by intro h; subst k; exact hn rfl),?_⟩
        simpa using kill
      | negSucc k =>
        refine ⟨k+1,Nat.succ_pos k,?_⟩
        change (-(↑(k+1) : ℤ)) • r = 0 at kill
        have hneg : -((↑(k+1) : ℤ) • r) = 0 := by
          simpa only [neg_smul] using kill
        have hpos : ((↑(k+1) : ℤ) • r) = 0 := neg_eq_zero.mp hneg
        simpa using hpos
    obtain ⟨k,hk,hkr⟩ := natkill
    obtain ⟨w,rfl⟩ := div k hk z
    rw [hr, ← smul_comm k r w, ← smul_assoc, hkr, zero_smul]
  · intro h
    obtain ⟨D,n,u,hn,hu,rows⟩ := complement h
    exact ⟨D,n,u,hn,hu,rows⟩

end
end Q484.JointCrystal
