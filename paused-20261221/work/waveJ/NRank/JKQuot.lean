import Q484.Unnumbered20.LatticeActualNext

namespace Q484.Height

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

theorem projections_of_kernel_le_powers [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (p : ℕ) (ι : X →+ Y)
    (cont : Continuous ι) (dense : DenseRange ι)
    (hk : ∀ n : ℕ, ι.ker ≤ (p^n • AddMonoidHom.id X : X →+ X).range) :
    ∀ n : ℕ, ∃ r : Y →+ X ⧸ (p^n • AddMonoidHom.id X : X →+ X).range,
      ∀ x, r (ι x) = QuotientAddGroup.mk x := by
  classical
  have onto : Function.Surjective ι := by
    intro y
    have hy := dense y
    rw [(isCompact_range cont).isClosed.closure_eq] at hy
    exact hy
  choose s hs using onto
  intro n
  let q := QuotientAddGroup.mk' (p^n • AddMonoidHom.id X : X →+ X).range
  have agree : ∀ x z, ι x = ι z → q x = q z := by
    intro x z hx
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    apply hk n
    change ι (x - z) = 0
    rw [map_sub, hx, sub_self]
  refine ⟨{ toFun := fun y => q (s y)
            map_zero' := by rw [agree (s 0) 0 (by rw [hs, map_zero]), map_zero]
            map_add' := by
              intro y z
              rw [agree (s (y + z)) (s y + s z) (by rw [hs, map_add, hs, hs]), map_add] },
          fun x => agree (s (ι x)) x (hs _)⟩

/-- The compatible families in the inverse limit of line 2272 form such a
subgroup. The kernel computation needs no compatibility equations. -/
theorem completion_family_kernel (p : ℕ)
    (families : AddSubgroup (∀ n : ℕ, X ⧸ (p^n • AddMonoidHom.id X : X →+ X).range))
    (diagonal : ∀ x : X, (fun n : ℕ =>
      QuotientAddGroup.mk' (p^n • AddMonoidHom.id X : X →+ X).range x) ∈ families) :
    ∃ ι : X →+ families, (∀ x n, (ι x).val n = QuotientAddGroup.mk x) ∧
      ∀ x, ι x = 0 ↔ ∀ n : ℕ, x ∈ (p^n • AddMonoidHom.id X : X →+ X).range := by
  let d : X →+ (∀ n : ℕ, X ⧸ (p^n • AddMonoidHom.id X : X →+ X).range) :=
    { toFun := fun x n => QuotientAddGroup.mk' (p^n • AddMonoidHom.id X : X →+ X).range x
      map_zero' := by funext n; exact map_zero (QuotientAddGroup.mk' _)
      map_add' := by intro x y; funext n; exact map_add (QuotientAddGroup.mk' _) x y }
  refine ⟨d.codRestrict families diagonal, fun _ _ => rfl, ?_⟩
  intro x
  constructor
  · intro hx n
    exact (QuotientAddGroup.eq_zero_iff _).mp
      (congrArg (fun y : families => y.val n) hx)
  · intro hx
    apply Subtype.ext
    funext n
    exact (QuotientAddGroup.eq_zero_iff _).mpr (hx n)

end Q484.Height
