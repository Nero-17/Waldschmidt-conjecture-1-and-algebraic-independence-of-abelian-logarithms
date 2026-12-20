import Q484.Main.LogarithmsRankFromATG25
import Q484.Spectral.SJPlaneUnit23

namespace Q484.Spectral
open Q484.Tensor Real
open scoped Classical

private theorem planePairPlaced484 {S : Type} [Fintype S] (Q : OrdinarySystem S)
    (q : Bool → S) (hq : Function.Injective q) (I : Set S) (hI : Set.range q = I)
    (F : ∀ s, Fintype (s ∈ I → ZMod 2)) :
    Q.placed q (fun _ => ZMod 2) (fun u => wireEnd (u false) (u true)) =
      @OrdinarySystem.value S _ Q (fun s => s ∈ I → ZMod 2) F (fullDiagonal I (ZMod 2)) := by
  subst I
  refine (Q.distinctWire q hq (ZMod 2)).trans ?_
  exact mainValueCongr Q (fun s => s ∈ Set.range q → ZMod 2) _ F _ _ rfl


theorem sjPlaneExistsFromATG484 (flat : atgComplexFlat25) :
    ∃ raw : ProbeGlobalCost, SJPlaneN7 raw := by
  obtain ⟨T, data, p, hp⟩ := flat
  have pos : 0 < T.dist (p (0,0)) (p (1,0)) := by
    rw [hp]
    norm_num [cartesianLength]
  have ordinary := data.ordinary (positivePlacementSystems data _ _ pos)
  obtain ⟨cost, h⟩ := probePlaneSeed T ordinary p hp
  refine ⟨cost, h.collapse, h.transport, ?_, ?_⟩
  · intro R _ _ y _
    obtain ⟨H,t,ht,_,placed⟩ := h.normal R y
    exact ⟨H,t,ht,placed⟩
  · intro y z _
    let x : Fin 2 → ℝ × ℝ := fun i => if i = 0 then y else z
    let q : Bool → Fin 2 := fun b => if b then 1 else 0
    have hq : Function.Injective q := by
      intro a b e
      cases a <;> cases b <;> simp [q] at *
    have hr : Set.range q = (({0,1} : Finset (Fin 2)) : Set (Fin 2)) := by
      rw [wire_range]
      simp [q]
    have hn : (fun u : Bool → ZMod 2 => wireEnd (u false) (u true)) ≠ 0 := by
      intro e
      have he := congrFun e (fun _ => 0)
      simp [wireEnd] at he
    obtain ⟨Q,t,_,value,placed⟩ := h.normal (Fin 2) x
    have hw := placed Bool q (fun _ => ZMod 2) _ hn
    rw [planePairPlaced484 Q q hq _ hr (fun u =>
      inferInstanceAs (Fintype (u ∈ ({0,1} : Finset (Fin 2)) → ZMod 2)))] at hw
    have hv := value (fun u => u ∈ ({0,1} : Finset (Fin 2)) → ZMod 2) _
      (fullDiagonal_ne_zero (({0,1} : Finset (Fin 2)) : Set (Fin 2)) (ZMod 2))
    have hx : x ∘ q = fun b : Bool => if b then z else y := by
      funext b
      cases b <;> rfl
    rw [hx] at hw
    exact hw.trans (hv.symm.trans (h.wire x 0 1 (by decide)))

#print axioms sjPlaneExistsFromATG484
end Q484.Spectral
