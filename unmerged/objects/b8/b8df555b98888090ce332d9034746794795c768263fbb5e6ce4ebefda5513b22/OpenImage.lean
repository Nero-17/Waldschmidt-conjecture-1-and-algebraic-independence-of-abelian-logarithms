import Q484.Height.WeierstrassAdele

namespace Q484.Height
open WeierstrassCurve.Affine

variable {K I : Type} [Field K] (W : WeierstrassCurve.Affine K)
    (L : Type) [Field L] [Algebra K L] [DecidableEq L] [Algebra.IsAlgebraic K L]
local notation "El" => Point (W.baseChange L)

theorem weierstrass_action_continuous :
    letI : TopologicalSpace El := ⊥
    letI := weierstrassAction W L
    ContinuousSMul (L ≃ₐ[K] L) El := by
  letI : TopologicalSpace El := ⊥
  letI : DiscreteTopology El := ⟨rfl⟩
  letI := weierstrassAction W L
  apply continuousSMul_iff_stabilizer_isOpen.mpr
  intro P
  cases P with
  | zero =>
    convert isOpen_univ (X := L ≃ₐ[K] L) using 1
    ext g
    simp
  | some x y h =>
    convert (stabilizer_isOpen_of_isIntegral (K := K) x).inter
      (stabilizer_isOpen_of_isIntegral (K := K) y) using 1
    ext g
    change Point.some (g x) (g y) _ = Point.some x y h ↔ g x = x ∧ g y = y
    simp

theorem allTorsionKernel_closed :
    IsClosed (allTorsionKernel W L : Set (L ≃ₐ[K] L)) := by
  letI : TopologicalSpace El := ⊥
  letI : DiscreteTopology El := ⟨rfl⟩
  letI := weierstrassAction W L
  letI : ContinuousSMul (L ≃ₐ[K] L) El := weierstrass_action_continuous W L
  have h : (allTorsionKernel W L : Set (L ≃ₐ[K] L)) =
      ⋂ n : ℕ, ⋂ x : killedBy (n+1) El, {g : L ≃ₐ[K] L | g • x.val = x.val} := by
    ext g
    simp only [allTorsionKernel,Set.mem_iInter,Set.mem_setOf_eq,Subgroup.mem_coe,
      Subgroup.mem_iInf]
    rfl
  rw [h]
  exact isClosed_iInter fun n => isClosed_iInter fun x =>
    isClosed_eq (continuous_id.smul continuous_const) continuous_const

variable [DecidableEq K] (P : I → W.Point)
    (q : Nat.Primes → ℕ → I → El)
    (hq : ∀ l i, l.val • q l 0 i = weierstrassBasePoint W L (P i))
    (step : ∀ l n i, l.val • q l (n+1) i = q l n i)

theorem adelicKummerMap_continuous :
    letI : TopologicalSpace El := ⊥
    Continuous (fun g : allTorsionKernel W L =>
      adelicKummerMap W L P q hq step (Additive.ofMul g)) := by
  letI : TopologicalSpace El := ⊥
  letI : DiscreteTopology El := ⟨rfl⟩
  letI := weierstrassAction W L
  letI : ContinuousSMul (L ≃ₐ[K] L) El := weierstrass_action_continuous W L
  apply Continuous.subtype_mk
  refine continuous_pi fun l => continuous_pi fun n => continuous_pi fun i => ?_
  change Continuous (fun g : allTorsionKernel W L => g.val • q l n i - q l n i)
  exact (continuous_subtype_val.smul continuous_const).sub continuous_const

end Q484.Height
