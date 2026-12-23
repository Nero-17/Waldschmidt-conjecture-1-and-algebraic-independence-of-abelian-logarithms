import N5AmbientStationCorrection
import N5OccurrenceQuotientFactor

namespace Q484.Tensor
open Module Q484.Smooth
open scoped Classical

private theorem n5ReadRank {K E V : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [AddCommGroup V] [Module K V] {s : ℕ}
    (C : Fin s → V →ₗ[K] E) (read : Fin s → E →ₗ[K] K) :
    finrank K (LinearMap.range (-LinearMap.pi (fun i => (read i).comp (C i)))) ≤
      ∑ i, finrank K (LinearMap.range (C i)) := by
  let P := ∀ i, ↥(LinearMap.range (C i))
  let out : P →ₗ[K] (Fin s → K) := LinearMap.pi fun i =>
    (read i).comp ((LinearMap.range (C i)).subtype.comp
      (LinearMap.proj i : P →ₗ[K] ↥(LinearMap.range (C i))))
  rw [LinearMap.range_neg]
  have h : LinearMap.range (LinearMap.pi (fun i => (read i).comp (C i))) ≤
      LinearMap.range out := by
    rintro _ ⟨x,rfl⟩
    exact ⟨fun i => ⟨C i x,x,rfl⟩,rfl⟩
  exact (Submodule.finrank_mono h).trans (out.finrank_range_le.trans_eq
    (Module.finrank_pi_fintype (R := K) (M := fun i => ↥(LinearMap.range (C i)))))

set_option maxHeartbeats 1600000 in
theorem n5AmbientReadStackDefect {K E F T Register Shift I : Type*}
    [Field K] [AddCommGroup T] [Module K T] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [Fintype F]
    (d J L k m R s : ℕ) (hd : 0 < d) (hJ : 0 < J)
    (hbudget : R^18 * (d * (L^k*m)) ≤ J)
    (box : Submodule K E) (direction : T)
    (differential : T →ₗ[K] (E →ₗ[K] (F × ↥(jetIndices d J) → K)))
    (left : I → F × ↥(jetIndices d J)) (right : Fin s → F × ↥(jetIndices d J))
    (hleft : ∀ i, (left i).2.val ∈ jetIndices d (J-L^k*m))
    (hright : ∀ i, (right i).2.val ∈ jetIndices d (J-L^k*m))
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
    let inner := fun z : {z : F × ↥(jetIndices d J) //
      z.2.val ∈ jetIndices d (J-L^k*m)} => z.val
    let allRows := LinearMap.pi (fun i =>
      (LinearMap.proj (inner i) : (F × ↥(jetIndices d J) → K) →ₗ[K] K).comp tensor)
    let S := LinearMap.ker allRows
    ∃ (term : ∀ i, Option (Fin (count i)) → (box →ₗ[K] E))
      (g : I ⊕ Fin s → (box ⧸ S) →ₗ[K] K),
      (∀ i, term i none = (D i).comp box.subtype) ∧
      (∀ i j, term i (some j) = box.subtype.comp (weight i j • boxWord1712 box
        (fun b => restrictBox1720 box (coupling b) (hc b))
        (fun r a => restrictBox1720 box (shift r a) (hs r a)) (word i j))) ∧
      (∀ i j, term i (some j) = (weight i j •
        ((word i j).map (Sum.elim coupling (fun u => shift u.1 u.2))).prod).comp box.subtype) ∧
      (∀ (x : box) i, g (.inl i) (S.mkQ x) = tensor x (left i)) ∧
      (∀ (x : box) i, g (.inr i) (S.mkQ x) = tensor x (right i)) ∧
      let defect := LinearMap.pi (fun i => (read i).comp (∑ j, term i (some j))) -
        (LinearMap.pi (fun i => g (.inr i))).comp S.mkQ
      defect = -LinearMap.pi (fun i => (read i).comp (term i none)) ∧
      finrank K (LinearMap.range defect) ≤
        ∑ i, finrank K (LinearMap.range ((D i).comp box.subtype)) := by
  intro tensor inner allRows S
  obtain ⟨term,hzero,hmain,hambient,_,heval,_⟩ :=
    n5AmbientStationCorrection box coupling shift hc hs R s count hn word weight D
  obtain ⟨g,_,_,gl,gr,_⟩ := (n5OccurrenceQuotientFactor d J L k m R hd hJ hbudget
    box direction differential left right hleft hright).1
  refine ⟨term,g,hzero,hmain,hambient,gl,gr,?_⟩
  intro defect
  have eq : defect = -LinearMap.pi (fun i => (read i).comp (term i none)) := by
    apply LinearMap.ext
    intro x
    funext i
    change read i ((∑ j, term i (some j)) x) - g (.inr i) (S.mkQ x) =
      -(read i (term i none x))
    have hrow : g (.inr i) (S.mkQ x) = read i ((∑ j, term i j) x) := by
      rw [heval i x]
      exact (gr x i).trans (rows x i)
    rw [hrow, Fintype.sum_option (term i), LinearMap.add_apply, map_add]
    abel
  refine ⟨eq,?_⟩
  rw [eq]
  refine (n5ReadRank (fun i => term i none) read).trans ?_
  apply Finset.sum_le_sum
  intro i _
  exact le_of_eq (congrArg (fun C : box →ₗ[K] E => finrank K (LinearMap.range C)) (hzero i))

#print axioms n5AmbientReadStackDefect
end Q484.Tensor
