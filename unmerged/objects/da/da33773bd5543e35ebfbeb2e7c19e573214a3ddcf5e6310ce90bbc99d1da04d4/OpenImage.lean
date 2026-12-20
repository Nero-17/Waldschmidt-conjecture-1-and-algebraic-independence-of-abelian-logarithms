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
    rfl
  | some x y h =>
    convert (stabilizer_isOpen_of_isIntegral (K := K) x).inter
      (stabilizer_isOpen_of_isIntegral (K := K) y) using 1
    ext g
    change Point.some (g.toAlgHom x) (g.toAlgHom y) _ = Point.some x y h ↔ g.toAlgHom x = x ∧ g.toAlgHom y = y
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
    change g ∈ allTorsionKernel W L ↔ _
    rw [allTorsionKernel,Subgroup.mem_iInf]
    simp only [Set.mem_iInter,Set.mem_setOf_eq]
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

variable [IsGalois K L]

theorem adelicKummer_open_of_index
    (hi : 0 < (adelicKummerMap W L P q hq step).range.index) :
    letI : TopologicalSpace El := ⊥
    IsOpen ((adelicKummerMap W L P q hq step).range : Set (adelicTate I El)) := by
  letI : TopologicalSpace El := ⊥
  letI : DiscreteTopology El := ⟨rfl⟩
  letI : CompactSpace (allTorsionKernel W L) :=
    isCompact_iff_compactSpace.mp (allTorsionKernel_closed W L).isCompact
  letI : (adelicKummerMap W L P q hq step).range.FiniteIndex :=
    AddSubgroup.finiteIndex_iff.mpr hi.ne'
  apply AddSubgroup.isOpen_of_isClosed_of_finiteIndex
  exact (isCompact_range (adelicKummerMap_continuous W L P q hq step)).isClosed

theorem adelicKummer_open_change_tower
    (hi : 0 < (adelicKummerMap W L P q hq step).range.index)
    (r : Nat.Primes → ℕ → I → El)
    (hr : ∀ l i, l.val • r l 0 i = weierstrassBasePoint W L (P i))
    (rs : ∀ l n i, l.val • r l (n+1) i = r l n i) :
    letI : TopologicalSpace El := ⊥
    IsOpen ((adelicKummerMap W L P r hr rs).range : Set (adelicTate I El)) := by
  apply adelicKummer_open_of_index
  rw [← adelicKummerMap_independent W L P q hq step r hr rs]
  exact hi

end Q484.Height

