import Q484.Height.WeierstrassAdele
import Q484.Signed.GaloisPoint
import Q484.HeightFull.Tower

namespace Q484.Height
open WeierstrassCurve.Affine

variable {K I : Type} [Field K] (W : WeierstrassCurve.Affine K)
    (L : Type) [Field L] [Algebra K L] [DecidableEq L] [Algebra.IsAlgebraic K L]
local notation "El" => Point (W.baseChange L)

theorem allTorsionKernel_closed :
    IsClosed (allTorsionKernel W L : Set (L ≃ₐ[K] L)) := by
  letI : TopologicalSpace El := ⊥
  letI : DiscreteTopology El := ⟨rfl⟩
  letI := weierstrassAction W L
  letI : ContinuousSMul (L ≃ₐ[K] L) El := Q484.Signed.galoisPointContinuous W L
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
  letI : ContinuousSMul (L ≃ₐ[K] L) El := Q484.Signed.galoisPointContinuous W L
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

theorem markedDivisionTower_open_of_index
    (hi : 0 < (adelicKummerMap W L P q hq step).range.index)
    (div : ∀ m : ℕ, 0 < m → Function.Surjective (fun a : El => m • a)) :
    letI : TopologicalSpace El := ⊥
    IsOpen ((adelicKummerMap W L P (markedDivisionTower W P div)
      (markedDivisionTower_start W P div) (markedDivisionTower_step W P div)).range :
      Set (adelicTate I El)) :=
  adelicKummer_open_change_tower W L P q hq step hi _ _ _

omit [Algebra.IsAlgebraic K L] [IsGalois K L] in
theorem markedDivisionTower_open_of_open
    (ho : letI : TopologicalSpace El := ⊥
      IsOpen ((adelicKummerMap W L P q hq step).range : Set (adelicTate I El)))
    (div : ∀ m : ℕ, 0 < m → Function.Surjective (fun a : El => m • a)) :
    letI : TopologicalSpace El := ⊥
    IsOpen ((adelicKummerMap W L P (markedDivisionTower W P div)
      (markedDivisionTower_start W P div) (markedDivisionTower_step W P div)).range :
      Set (adelicTate I El)) := by
  rw [← adelicKummerMap_independent W L P q hq step (markedDivisionTower W P div)
    (markedDivisionTower_start W P div) (markedDivisionTower_step W P div)]
  exact ho

end Q484.Height


