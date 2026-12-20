import Q484.CMGrid25.ModelAction

namespace Q484.JointCrystal
open Q484.Geometry Q484.Height WeierstrassCurve.Affine Filter Q484.Rank
noncomputable section

def cmActualPointModule {G R : Type*} [AddCommGroup G] [Ring R]
    (ρ : R →+* AddMonoid.End G) : Module R G where
  smul r z := ρ r z
  one_smul z := by change ρ 1 z = z; rw [map_one] <;> rfl
  mul_smul r s z := by change ρ (r*s) z = ρ r (ρ s z); rw [map_mul] <;> rfl
  smul_zero r := map_zero (ρ r)
  smul_add r x y := map_add (ρ r) x y
  add_smul r s z := by change ρ (r+s) z = ρ r z + ρ s z; rw [map_add] <;> rfl
  zero_smul z := by change ρ 0 z = 0; rw [map_zero] <;> rfl

theorem cmActualPoint_smul {G R C : Type*} [AddCommGroup G] [CommRing R] [Field C]
    (ρ : R →+* AddMonoid.End G) (e : TensorProduct ℤ ℚ R ≃+* C) (r : R) (z : G) :
    letI := cmActualPointModule ρ
    letI := cmPointAction G e
    rationalTensor G (ρ r z) = cmPointEmbedding e r • rationalTensor G z := by
  letI := cmActualPointModule ρ
  exact cmPointEmbedding_smul e r z

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L] [Algebra K L]
  [DecidableEq K] [DecidableEq L] (W : WeierstrassCurve.Affine K)
local notation "El" => Point (W.baseChange L)

/-- Each coordinate of the geometric quasi-projection must act through the
integral order. Injectivity of its embedding already detects zero coefficients. -/
theorem cm_bertrand_actual_action (P : I → W.Point) (tower : Nat.Primes → ℕ → I → El)
    (start : ∀ l j, l.val • tower l 0 j = weierstrassBasePoint W L (P j))
    (step : ∀ m k i, m.val • tower m (k+1) i = tower m k i)
    (H : AddSubgroup (I → El))
    {C : Type*} [Field C] [CharZero C]
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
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
  exact cm_bertrand_end_action W P tower start step H e indep multiple div complement relative

end
end Q484.JointCrystal

