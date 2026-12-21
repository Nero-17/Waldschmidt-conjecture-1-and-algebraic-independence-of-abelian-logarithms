import JActualNative17V11omitted
import JActualNative17V11relabel
namespace Q484.Native1421
open scoped Classical
private theorem labelFilterSubset17 {α : Type} {s : Finset α} {p q : α → Prop}
    {dp : DecidablePred p} {dq : DecidablePred q} (h : ∀ x, p x → q x) :
    @Finset.filter α p dp s ⊆ @Finset.filter α q dq s := by
  letI : DecidablePred p := dp
  letI : DecidablePred q := dq
  intro x hx
  obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hs, h x hp⟩

theorem hpActualLabelOmission (r N : ℕ) [NeZero N]
    {W : Type} [AddCommGroup W] [Module (ZMod N) W] [Fintype W]
    (δ : (Fin (r+2) → Fin 2 → ZMod N) × W) :
    (Finset.univ.filter (fun x : ZMod N × ((Fin (r+2) → Fin 2 → ZMod N) × W) =>
      ∃ i, (divisionRelabel δ x).2.1 i = 0)).card * N^2 ≤
      (r+2) * Fintype.card (ZMod N × ((Fin (r+2) → Fin 2 → ZMod N) × W)) := by
  let π : Fin (r+2) → (ZMod N × ((Fin (r+2) → Fin 2 → ZMod N) × W)) →+ (Fin 2 → ZMod N) :=
    fun i => { toFun := fun x => x.2.1 i
               map_zero' := rfl
               map_add' := fun _ _ => rfl }
  have hπ (i : Fin (r+2)) : Function.Surjective (π i) :=
    fun v => ⟨(0,(fun _ => v,0)),rfl⟩
  have hcard : Fintype.card (Fin 2 → ZMod N) = N^2 := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  refine le_trans ?_ (hpOmitted_relabel r N hcard π hπ (divisionRelabel (N:=N) δ).toAddEquiv)
  apply Nat.mul_le_mul_right
  apply Finset.card_le_card
  apply labelFilterSubset17
  intro x hx
  exact hx

#print axioms hpActualLabelOmission
end Q484.Native1421
