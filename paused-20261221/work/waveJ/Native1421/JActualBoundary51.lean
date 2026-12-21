import JActualMinimal51
import JActualSlope51
import JActualSort51
namespace Q484.Perimeter
open Q484.Tensor Q484.Spectral
set_option maxHeartbeats 1200000

theorem existsBoundary51 (V : Set (ℝ × ℝ)) (hf : V.Finite) (hn : V.Nonempty) :
    ∃ (p : ℕ → ℝ × ℝ) (n : ℕ), boundaryOrder51 p n ∧
      boundarySites51 p n ⊆ V ∧ convexHull ℝ (boundarySites51 p n) = convexHull ℝ V := by
  classical
  obtain ⟨S,hs,ns,sub,hull,minimal⟩ := minimalHull51 V hf hn
  obtain ⟨t,O,ho,pos⟩ := exposedOrigin51 S hs ns
  have hfinite : (S \ {O}).Finite := hs.subset (fun _ hx => hx.1)
  let T := hfinite.toFinset
  have hT : (↑T : Set (ℝ × ℝ)) = S \ {O} := by simp [T]
  have hinj : Set.InjOn (slope51 O t) (↑T : Set (ℝ × ℝ)) := by
    rw [hT]
    exact slopeInj51 S O t ho pos minimal
  obtain ⟨p,h0,hp,mem,lt⟩ := enumerate51 T (slope51 O t) O hinj
  have he : boundarySites51 p T.card = S := by
    rw [hp,hT]
    ext x
    simp only [Set.mem_insert_iff,Set.mem_diff,Set.mem_singleton_iff]
    by_cases hx : x = O
    · subst x
      simp [ho]
    · simp [hx]
  have hmem (i : ℕ) (hi : 0 < i) (hi' : i ≤ T.card) : p i ∈ S \ {O} := by
    rw [← hT]
    exact mem i hi hi'
  have ray (i j : ℕ) (hi : 0 < i) (hij : i < j) (hj : j ≤ T.card) :
      0 < turn51 O (p i) (p j) := by
    have a := hmem i hi (by omega)
    have b := hmem j (by omega) hj
    exact slopeTurn51 (t := t) (pos _ a.1 a.2) (pos _ b.1 b.2) (lt i j hi hij hj)
  have turn (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k ≤ T.card) :
      0 < turn51 (p i) (p j) (p k) := by
    by_cases hi : i = 0
    · subst i
      rw [h0]
      exact ray j k hij hjk hk
    have a := hmem i (by omega) (by omega)
    have b := hmem j (by omega) (by omega)
    have c := hmem k (by omega) hk
    have ab : p i ≠ p j := fun e => (lt i j (by omega) hij (by omega)).ne (congrArg _ e)
    have bc : p j ≠ p k := fun e => (lt j k (by omega) hjk hk).ne (congrArg _ e)
    by_contra! bad
    have inside := interior51 O (p i) (p j) (p k) (ray i j (by omega) hij (by omega))
      (ray j k (by omega) hjk hk) (ray i k (by omega) (by omega) hk) bad
    apply minimal _ b.1
    refine convexHull_mono ?_ inside
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with hx | rfl | rfl
    · rw [hx]
      exact ⟨ho,Ne.symm (show p j ≠ O from b.2)⟩
    · exact ⟨a.1,ab⟩
    · exact ⟨c.1,bc.symm⟩
  refine ⟨p,T.card,?_,by rw [he]; exact sub,by rw [he]; exact hull⟩
  intro i j k l hij hjk hkl hl
  exact cross51 _ _ _ _ (turn i j k hij hjk (by omega))
    (turn i j l hij (by omega) hl) (turn i k l (by omega) hkl hl) (turn j k l hjk hkl hl)

theorem existsOrderedLength51 (V : Set (ℝ × ℝ)) (hf : V.Finite) (hn : V.Nonempty) :
    ∃ (p : ℕ → ℝ × ℝ) (n : ℕ), boundaryOrder51 p n ∧
      boundarySites51 p n ⊆ V ∧ convexHull ℝ (boundarySites51 p n) = convexHull ℝ V ∧
      closedSum51 cartesianLength p n =
        ∫ θ in (0 : ℝ)..Real.pi, width (convexHull ℝ V) θ := by
  obtain ⟨p,n,h,sub,eq⟩ := existsBoundary51 V hf hn
  exact ⟨p,n,h,sub,eq,orderedHullIntegral51 p n h V eq⟩
end Q484.Perimeter
