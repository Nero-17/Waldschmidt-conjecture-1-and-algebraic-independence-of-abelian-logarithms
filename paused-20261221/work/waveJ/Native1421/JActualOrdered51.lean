import JATGAppHull
import Q484.Perimeter.Expansion

namespace Q484.Perimeter
open Q484.Tensor Q484.Spectral
noncomputable section

def boundarySites51 (p : ℕ → ℝ × ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  p '' (↑(Finset.range (n+1)) : Set ℕ)

/-- Alternating endpoints in the boundary order have intersecting diagonals. -/
def boundaryOrder51 (p : ℕ → ℝ × ℝ) (n : ℕ) : Prop :=
  ∀ i j k l : ℕ, i < j → j < k → k < l → l ≤ n →
    (segment ℝ (p i) (p k) ∩ segment ℝ (p j) (p l)).Nonempty

def closedSum51 (d : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (p : ℕ → ℝ × ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, d (p i) (p (i+1))) + d (p n) (p 0)

private theorem boundaryCross51 (p : ℕ → ℝ × ℝ) (n : ℕ) (h : boundaryOrder51 p (n+1)) :
    ∀ y ∈ boundarySites51 p n, ∃ z, z ∈ segment ℝ (p (n+1)) y ∧
      z ∈ segment ℝ (p 0) (p n) := by
  rintro _ ⟨i,hi,rfl⟩
  have hil := Finset.mem_range.mp hi
  by_cases h0 : i = 0
  · subst i
    exact ⟨p 0, ⟨0,1,le_rfl,zero_le_one,by norm_num,by simp⟩,
      ⟨1,0,zero_le_one,le_rfl,by norm_num,by simp⟩⟩
  by_cases hn : i = n
  · subst i
    exact ⟨p n, ⟨0,1,le_rfl,zero_le_one,by norm_num,by simp⟩,
      ⟨0,1,le_rfl,zero_le_one,by norm_num,by simp⟩⟩
  obtain ⟨z,hz,hz'⟩ := h 0 i n (n+1) (by omega) (by omega) (by omega) le_rfl
  obtain ⟨a,b,ha,hb,hab,he⟩ := hz'
  exact ⟨z,⟨b,a,hb,ha,by linarith,by rw [add_comm]; exact he⟩,hz⟩

theorem orderedBoundary51 (p : ℕ → ℝ × ℝ) (n : ℕ) (h : boundaryOrder51 p n) :
    closedSum51 cartesianLength p n = 2 * δ (boundarySites51 p n) ∧
    ∀ θ, closedSum51 (fun a b => |proj θ a - proj θ b|) p n =
      2 * width (boundarySites51 p n) θ := by
  induction n with
  | zero =>
    have he : boundarySites51 p 0 = {p 0} := by simp [boundarySites51]
    rw [he]
    simp [closedSum51, cartesianLength, δ, width]
  | succ n ih =>
    obtain ⟨hlen,hvar⟩ := ih (fun i j k l hij hjk hkl hl =>
      h i j k l hij hjk hkl (Nat.le_succ_of_le hl))
    have hs : (boundarySites51 p n).Finite := (Finset.range (n+1)).finite_toSet.image p
    have ha : p 0 ∈ boundarySites51 p n := ⟨0,Finset.mem_range.mpr (by omega),rfl⟩
    have hb : p n ∈ boundarySites51 p n := ⟨n,Finset.mem_range.mpr (by omega),rfl⟩
    have cross := boundaryCross51 p n h
    have he : boundarySites51 p (n+1) = insert (p (n+1)) (boundarySites51 p n) := by
      unfold boundarySites51
      rw [Finset.range_add_one, Finset.coe_insert, Set.image_insert_eq]
    rw [he]
    constructor
    · have step := chord_increment hs ha hb cross
      have sym (a b : ℝ × ℝ) : cartesianLength a b = cartesianLength b a := by
        unfold cartesianLength
        congr 1
        ring
      unfold closedSum51 at hlen ⊢
      rw [Finset.sum_range_succ, sym (p (n+1)) (p 0)]
      rw [sym (p n) (p 0)] at hlen
      linarith only [hlen,step]
    · intro θ
      have step := chord_projection hs ha hb cross θ
      rw [width_triple, width_pair, abs_sub_comm (proj θ (p (n+1))) (proj θ (p 0))] at step
      have prev := hvar θ
      simp only [closedSum51] at prev ⊢
      rw [Finset.sum_range_succ, abs_sub_comm (proj θ (p (n+1))) (proj θ (p 0))]
      rw [abs_sub_comm (proj θ (p n)) (proj θ (p 0))] at prev
      linarith only [prev,step]

theorem orderedHullIntegral51 (p : ℕ → ℝ × ℝ) (n : ℕ) (h : boundaryOrder51 p n)
    (V : Set (ℝ × ℝ)) (eq : convexHull ℝ (boundarySites51 p n) = convexHull ℝ V) :
    closedSum51 cartesianLength p n =
      ∫ θ in (0 : ℝ)..Real.pi, width (convexHull ℝ V) θ := by
  have hs : (boundarySites51 p n).Finite := (Finset.range (n+1)).finite_toSet.image p
  have hn : (boundarySites51 p n).Nonempty := ⟨p 0,0,Finset.mem_range.mpr (by omega),rfl⟩
  rw [← eq, hullWidth1509 _ hs hn, (orderedBoundary51 p n h).1, δ]
  ring

end
end Q484.Perimeter
