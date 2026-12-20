import Q484.CMGrid25.GeometryRows
import Q484.Rank.EndTensor
import Q484.Rank.DivisionAlgebra

namespace Q484.JointCrystal
open Q484.Geometry Q484.Height WeierstrassCurve.Affine Filter Q484.Rank
noncomputable section

section
variable {R C : Type*} [CommRing R] [Field C]

def cmPointAction (G : Type*) [AddCommGroup G] [Module R G]
    (e : TensorProduct ℤ ℚ R ≃+* C) : Module C (TensorProduct ℤ ℚ G) :=
  letI := endTensorModule R G
  Module.compHom _ e.symm.toRingHom

def cmPointEmbedding (e : TensorProduct ℤ ℚ R ≃+* C) : R →+* C :=
  e.toRingHom.comp
    { (rationalTensor R) with
      map_one' := rationalTensor_one
      map_mul' := rationalTensor_mul }

theorem cmPointEmbedding_injective [IsDomain R] [CharZero R]
    (e : TensorProduct ℤ ℚ R ≃+* C) : Function.Injective (cmPointEmbedding e) := by
  intro x y h
  have he : rationalTensor R x = rationalTensor R y := e.injective h
  obtain ⟨n, hn, hz⟩ := (rationalTensor_eq_zero_iff (x-y)).mp (by rw [map_sub, he, sub_self])
  rw [zsmul_eq_mul] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hn))

theorem cmPointEmbedding_smul {G : Type*} [AddCommGroup G] [Module R G]
    (e : TensorProduct ℤ ℚ R ≃+* C) (r : R) (z : G) :
    letI := cmPointAction G e
    rationalTensor G (r • z) = cmPointEmbedding e r • rationalTensor G z := by
  letI := endTensorModule R G
  change rationalTensor G (r • z) = e.symm (e (rationalTensor R r)) • rationalTensor G z
  rw [e.symm_apply_apply, endTensor_smul]

end

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L] [Algebra K L]
  [DecidableEq K] [DecidableEq L] (W : WeierstrassCurve.Affine K)
local notation "El" => Point (W.baseChange L)

/-- Each coordinate of the geometric quasi-projection must act through the
integral order. Injectivity of its embedding already detects zero coefficients. -/
theorem cm_bertrand_end_action (P : I → W.Point) (tower : Nat.Primes → ℕ → I → El)
    (start : ∀ l j, l.val • tower l 0 j = weierstrassBasePoint W L (P j))
    (step : ∀ m k i, m.val • tower m (k+1) i = tower m k i)
    (H : AddSubgroup (I → El))
    {C : Type*} [Field C] [CharZero C]
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [Module R El]
    (e : TensorProduct ℤ ℚ R ≃+* C)
    (indep : letI := cmPointAction El e
             LinearIndependent C (fun i => rationalTensor El
               (weierstrassBasePoint W L (P i))))
    (multiple : ∃ m : ℕ, 0 < m ∧ m • (fun i => weierstrassBasePoint W L (P i)) ∈ H)
    (div : ∀ n : ℕ, 0 < n → Function.Surjective (fun z : El => n • z))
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
  letI := cmPointAction El e
  exact cm_bertrand_rows W P tower start step H (AddMonoidHom.id El) indep multiple div
    (cmPointEmbedding e) (cmPointEmbedding_injective e)
    (fun r z => cmPointEmbedding_smul e r z) complement relative

end
end Q484.JointCrystal
