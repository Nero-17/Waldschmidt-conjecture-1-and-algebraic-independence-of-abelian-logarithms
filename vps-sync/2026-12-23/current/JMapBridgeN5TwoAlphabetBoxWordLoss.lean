import N5TwoBoxCouplings
import N5AmbientOrderedRankLoss

namespace Q484.Tensor
open Module
open scoped Classical
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 8192

-- Q484Recovery100 → N5Rank 的逐词调用处用本声明消去保盒及整词差秩参数。
-- Recovery104 可取中间的盒上逐次损失。直接按原词递推，避免重编号。
theorem n5TwoAlphabetBoxWordLoss
    {X W R V L Label Shift : Type} {N : ℕ}
    [Fintype R] [Fintype X] [Fintype W]
    (box : R → Fin N → Label) (chosen : R → Label)
    (T : Bool → V → Matrix X X ℂ) (u : Bool → L → (R → Fin N) → W → V)
    (l : Bool → Bool → L)
    (M : Bool → R → Shift → Matrix (Fin N) (Fin N) ℂ)
    (hz : ∀ t r a i j, box r i ≠ box r j → M t r a i j = 0)
    (w : List (Bool ⊕ (R × Shift))) :
    let B := n5CommonBox X W box chosen
    let C := fun t b => (n5InnerBoxLetter (T t) (u t) (l t) b).mulVecLin
    let S := fun t r a => (n5Lift X W r (M t r a)).mulVecLin
    let A := fun t => Sum.elim (C t) (fun p : R × Shift => S t p.1 p.2)
    ∃ hc : ∀ t b, ∀ x ∈ B, C t b x ∈ B,
    ∃ hs : ∀ t r a, ∀ x ∈ B, S t r a x ∈ B,
    let F := fun t => boxWord1712 B
      (fun b => restrictBox1720 B (C t b) (hc t b))
      (fun r a => restrictBox1720 B (S t r a) (hs t r a))
    let D := fun i => A false i - A true i
    let loss := fun i => finrank ℂ (LinearMap.range ((D i).comp B.subtype))
    let d := ((w.map (A false)).prod - (w.map (A true)).prod).comp B.subtype
    finrank ℂ (LinearMap.range (F false w - F true w)) =
      finrank ℂ (LinearMap.range d) ∧
    finrank ℂ (LinearMap.range d) ≤ (w.map loss).sum ∧
    (w.map loss).sum ≤ (w.map (fun i => finrank ℂ (LinearMap.range (D i)))).sum := by
  intro B C S A
  have hc : ∀ t b, ∀ x ∈ B, C t b x ∈ B :=
    fun t => n5InnerBoxLetter_preserves (T t) (u t) (l t) box chosen
  have hs : ∀ t r a, ∀ x ∈ B, S t r a x ∈ B :=
    fun t => (n5CommonBoxProjection X W box chosen (M t) (hz t)).2.2.2.2.2
  refine ⟨hc, hs, ?_⟩
  intro F D loss d
  have emb (t) (v : List (Bool ⊕ (R × Shift))) (x : B) :
      B.subtype (F t v x) = (v.map (A t)).prod (B.subtype x) :=
    embedWord1720 B (C t) (S t) (hc t) (hs t) v x
  let diff := fun v : List (Bool ⊕ (R × Shift)) =>
    ((v.map (A false)).prod - (v.map (A true)).prod).comp B.subtype
  have eq : d = B.subtype.comp (F false w - F true w) := by
    apply LinearMap.ext
    intro x
    simp only [d, LinearMap.comp_apply, LinearMap.sub_apply, map_sub, emb]
  refine ⟨?_, ?_, ?_⟩
  · rw [eq, LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective B.subtype B.subtype_injective _).finrank_eq
  · change finrank ℂ (LinearMap.range (diff w)) ≤ _
    clear eq d
    induction w with
    | nil => simp [diff]
    | cons i v ih =>
      have step : diff (i :: v) =
          ((D i).comp B.subtype).comp (F true v) + (A false i).comp (diff v) := by
        apply LinearMap.ext
        intro x
        simp only [diff, D, List.map_cons, List.prod_cons, LinearMap.comp_apply,
          LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, map_sub, emb]
        abel
      rw [step, List.map_cons, List.sum_cons]
      refine (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
        ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (add_le_add ?_ ?_))
      · exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
      · rw [LinearMap.range_comp]
        exact (Submodule.finrank_map_le _ _).trans ih
  · clear eq d
    induction w with
    | nil => exact le_rfl
    | cons i v ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)) ih

#print axioms n5TwoAlphabetBoxWordLoss
end Q484.Tensor
