import Q484.Spectral.SJPlanePrice23
import Q484.Tensor.ProbeOneDistance
namespace Q484.Spectral
open Q484.Tensor Real
open scoped Classical

private theorem sjUnitPlaced23 (Q : OrdinarySystem Bool) (I : Set Bool)
    (hI : Set.range (id : Bool → Bool) = I)
    (F : ∀ s, Fintype (s ∈ I → ZMod 2)) :
    Q.placed id (fun _ => ZMod 2) (fun u => wireEnd (u false) (u true)) =
      @OrdinarySystem.value Bool _ Q (fun s => s ∈ I → ZMod 2) F (fullDiagonal I (ZMod 2)) := by
  subst I
  refine (Q.distinctWire id Function.injective_id (ZMod 2)).trans ?_
  exact mainValueCongr Q (fun s => s ∈ Set.range (id : Bool → Bool) → ZMod 2) _ F _ _ rfl

theorem sjPlaneUnit23 {Δ : Set (ℝ × ℝ) → ℝ} (F : FlatCost Δ)
    (pair : ∀ p q, Δ {p,q} = (cartesianLength p q + cartesianLength q p) / 2)
    (y z : ℝ × ℝ) (hy : y ≠ z) :
    F.cost Bool (fun b => if b then z else y) (fun _ => ZMod 2)
      (fun u => wireEnd (u false) (u true)) = cartesianLength y z := by
  let x : Bool → ℝ × ℝ := fun b => if b then z else y
  have hx : Function.Injective x := by
    intro a b e
    cases a <;> cases b <;> first | rfl | exact (hy e).elim | exact (hy e.symm).elim
  obtain ⟨Q,t,n⟩ := F.normal Bool x hx
  have hn : (fun u : Bool → ZMod 2 => wireEnd (u false) (u true)) ≠ 0 := by
    intro e
    have h := congrFun e (fun _ => 0)
    simp [wireEnd] at h
  refine (n.placed (id : Bool → Bool) (fun _ => ZMod 2) _ hn).trans ?_
  rw [sjUnitPlaced23 Q Set.univ (by simp) (fun i =>
    inferInstanceAs (Fintype (i ∈ (Set.univ : Set Bool) → ZMod 2))),
    probe_univ_diagonal_value, ZMod.card, Nat.cast_ofNat,
    div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne', mul_one,
    n.selector (F.binary Bool x hx)]
  have hr : Set.range x = {y,z} := by rw [wire_range]; rfl
  have hs : cartesianLength z y = cartesianLength y z := by
    unfold cartesianLength
    congr 1
    ring
  rw [hr, pair, hs, add_self_div_two]

#print axioms sjPlaneUnit23
end Q484.Spectral
