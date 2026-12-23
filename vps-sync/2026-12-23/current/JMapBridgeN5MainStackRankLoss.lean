import N5AmbientReadStackDefect

namespace Q484.Tensor
open Module Q484.Smooth
open scoped Classical

private theorem stackLossBound {K V U W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [AddCommGroup U] [Module K U]
    [AddCommGroup W] [Module K W] (A : V →ₗ[K] U) (B C : V →ₗ[K] W) :
    finrank K (LinearMap.range (A.prod (B + C))) ≤
      finrank K (LinearMap.range (A.prod B)) + finrank K (LinearMap.range C) := by
  let out : (LinearMap.range (A.prod B) × LinearMap.range C) →ₗ[K] U × W :=
    { toFun := fun p => p.1.val + (0, p.2.val)
      map_add' := by intro x y; ext <;> simp <;> abel
      map_smul' := by intro c x; ext <;> simp [smul_add] }
  have h : LinearMap.range (A.prod (B + C)) ≤ LinearMap.range out := by
    rintro _ ⟨x,rfl⟩
    refine ⟨(⟨_,x,rfl⟩,⟨_,x,rfl⟩),?_⟩
    change (A x + 0, B x + C x) = (A x, B x + C x)
    rw [add_zero]
  exact (Submodule.finrank_mono h).trans (out.finrank_range_le.trans_eq
    (by rw [Module.finrank_prod]))

-- Q484Recovery103 → N5Factor: instantiate left/right, cover and rows at the
-- actual coordinate readout, discharging hc, hs, hn and hbudget there.
-- Only Q uses the inner quotient kernel. P removes the right correction.
set_option maxHeartbeats 1600000 in
theorem n5MainStackRankLoss {K E F T Register Shift I : Type*}
    [Field K] [AddCommGroup T] [Module K T] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [Fintype F]
    (d J L k m R s : ℕ) (hd : 0 < d) (hJ : 0 < J)
    (hbudget : R^18 * (d * (L^k*m)) ≤ J)
    (box : Submodule K E) (direction : T)
    (differential : T →ₗ[K] (E →ₗ[K] (F × ↥(jetIndices d J) → K)))
    (left : I → F × ↥(jetIndices d J)) (right : Fin s → F × ↥(jetIndices d J))
    (hleft : ∀ i, (left i).2.val ∈ jetIndices d (J-L^k*m))
    (hright : ∀ i, (right i).2.val ∈ jetIndices d (J-L^k*m))
    (cover : ∀ z : F × ↥(jetIndices d J), z.2.val ∈ jetIndices d (J-L^k*m) →
      (∃ i, left i = z) ∨ (∃ i, right i = z))
    (coupling : Bool → Module.End K E) (shift : Register → Shift → Module.End K E)
    (hc : ∀ b, ∀ x ∈ box, coupling b x ∈ box)
    (hs : ∀ r a, ∀ x ∈ box, shift r a x ∈ box)
    (count : Fin s → ℕ) (hn : ∀ i, count i ≤ 3 * R)
    (word : ∀ i, Fin (count i) → List (Bool ⊕ (Register × Shift)))
    (weight : ∀ i, Fin (count i) → K) (D : Fin s → Module.End K E)
    (read : Fin s → E →ₗ[K] K)
    (rows : ∀ (x : box) i, differential direction x.val (right i) =
      read i (D i (box.subtype x) + ∑ j, weight i j •
        ((word i j).map (Sum.elim coupling (fun u => shift u.1 u.2))).prod (box.subtype x))) :
    let tensor := (differential direction).comp box.subtype
    let A := LinearMap.pi fun i =>
      (LinearMap.proj (left i) : (F × ↥(jetIndices d J) → K) →ₗ[K] K).comp tensor
    let B := LinearMap.pi fun i =>
      (LinearMap.proj (right i) : (F × ↥(jetIndices d J) → K) →ₗ[K] K).comp tensor
    let C := LinearMap.pi fun i => (read i).comp ((D i).comp box.subtype)
    let Q := A.prod B
    let P := A.prod (B - C)
    let δ := ∑ i, finrank K (LinearMap.range ((D i).comp box.subtype))
    finrank K (LinearMap.range Q) ≤ finrank K (LinearMap.range P) + δ ∧
    finrank K (LinearMap.range P) ≤ finrank K (LinearMap.range Q) + δ ∧
    R^18 * finrank K (LinearMap.range tensor) ≤
      R^18 * (finrank K (LinearMap.range P) + δ) + Fintype.card F * (jetIndices d J).card := by
  intro tensor A B C Q P δ
  obtain ⟨term, g, hnone, _, _, _, _, he, hd'⟩ :=
    n5AmbientReadStackDefect d J L k m R s hd hJ hbudget box direction differential
      left right hleft hright coupling shift hc hs count hn word weight D read rows
  have hC : LinearMap.pi (fun i => (read i).comp (term i none)) = C := by
    apply LinearMap.ext
    intro x
    funext i
    change read i (term i none x) = read i (((D i).comp box.subtype) x)
    rw [hnone i]
  rw [he, hC] at hd'
  have neg : finrank K (LinearMap.range (-C)) ≤ δ := hd'
  have pos := neg
  rw [LinearMap.range_neg] at pos
  have up := stackLossBound A (B - C) C
  rw [sub_add_cancel] at up
  have bound : finrank K (LinearMap.range Q) ≤ finrank K (LinearMap.range P) + δ :=
    up.trans (Nat.add_le_add_left pos _)
  refine ⟨bound, ?_, ?_⟩
  · unfold P
    rw [sub_eq_add_neg]
    exact (stackLossBound A B (-C)).trans (Nat.add_le_add_left neg _)
  · obtain ⟨eq, _, cost⟩ := (n5OccurrenceQuotientFactor d J L k m R hd hJ hbudget
      box direction differential left right hleft hright).2 cover
    rw [eq] at cost
    exact cost.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _)

#print axioms n5MainStackRankLoss
end Q484.Tensor
