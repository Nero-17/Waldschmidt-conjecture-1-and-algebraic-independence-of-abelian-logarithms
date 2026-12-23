import Mathlib

open AlgebraicGeometry CategoryTheory Order
namespace Q484.N6FiniteMapDenseCover
universe u v
set_option backward.isDefEq.respectTransparency false

private theorem dimPoints (Y : Scheme.{u}) :
    topologicalKrullDim Y = krullDim Y :=
  Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))

set_option maxHeartbeats 1600000

private theorem pointBound {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (x : X) : (coheight (f x) : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  rw [dimPoints, Topology.IsOpenEmbedding.coheight_eq (x := x) _ f.isOpenEmbedding]
  exact coheight_le_krullDim x

theorem coverBound (Y : Scheme.{u}) {ι : Type v} (U : ι → Y.Opens)
    (cover : ∀ y : Y, ∃ i, y ∈ U i) (g : ℕ)
    (localDim : ∀ i, topologicalKrullDim (U i) ≤ (g : WithBot ℕ∞)) :
    topologicalKrullDim Y ≤ (g : WithBot ℕ∞) := by
  rw [dimPoints, Order.krullDim_eq_iSup_coheight]
  apply iSup_le
  intro y
  obtain ⟨i,hi⟩ := cover y
  let x : (U i).toScheme := ⟨y,hi⟩
  exact (pointBound (U i).ι x).trans (localDim i)

theorem dominant {X Y : Scheme.{u}} [Nonempty X] [IrreducibleSpace Y]
    (f : X ⟶ Y) [AlgebraicGeometry.IsFinite f]
    {ι : Type v} (U : ι → Y.Opens) (cover : ∀ y : Y, ∃ i, y ∈ U i)
    (g : ℕ) (dimX : topologicalKrullDim X = (g : WithBot ℕ∞))
    (localDim : ∀ i, topologicalKrullDim (U i) ≤ (g : WithBot ℕ∞)) :
    IsDominant f := by
  have bound := coverBound Y U cover g localDim
  rw [dimPoints] at bound
  have strict : StrictMono (fun x : X => f x) := by
    intro x y h
    have hxy : y ⤳ x := h.le
    have hmap : f y ⤳ f x := hxy.map f.continuous
    refine lt_iff_le_not_ge.mpr ⟨hmap, ?_⟩
    intro hrev
    have he : f y = f x := (hmap.antisymm (show f x ⤳ f y from hrev)).eq
    have hyx : y = x := (f.isDiscrete_preimage_singleton (f x)).eq_of_specializes
      hxy he rfl
    exact h.ne hyx.symm
  by_contra hnd
  have hlt (x : X) : f x < genericPoint Y := by
    refine lt_iff_le_not_ge.mpr ⟨genericPoint_specializes _, ?_⟩
    intro h
    apply hnd
    constructor
    intro y
    have hs : f x ⤳ y := (show f x ⤳ genericPoint Y from h).trans (genericPoint_specializes y)
    exact closure_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self x))
      (specializes_iff_mem_closure.mp hs)
  have hgeneric : height (genericPoint Y) ≤ (g : ℕ∞) := by
    apply WithBot.coe_le_coe.mp
    rw [WithBot.coe_natCast]
    exact (height_le_krullDim _).trans bound
  have step : (⨆ x : X, height x) + 1 ≤ (g : ℕ∞) := by
    rw [ENat.iSup_add]
    apply iSup_le
    intro x
    exact (add_le_add (height_le_height_apply_of_strictMono _ strict x) (le_refl (1 : ℕ∞))).trans
      ((height_add_one_le (hlt x)).trans hgeneric)
  rw [dimPoints, krullDim_eq_iSup_height_of_nonempty, ← WithBot.coe_natCast,
    WithBot.coe_inj] at dimX
  rw [dimX] at step
  exact (not_lt_of_ge step) ((ENat.lt_add_one_iff (ENat.natCast_ne_top g)).mpr le_rfl)

#print axioms coverBound
#print axioms dominant
end Q484.N6FiniteMapDenseCover
