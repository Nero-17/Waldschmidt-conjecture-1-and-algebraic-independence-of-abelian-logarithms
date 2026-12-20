import Q484.HeightFull.MarkedUnitFiniteWindows
import Q484.HeightFull.MarkedUnitSeparation

namespace Q484.HeightFull
open Q484.Height.MarkedUnit
open scoped Classical
variable {F : Type} [Field F] [CharZero F] {g₂ g₃ : F}

def markedPointBad (v : AbsoluteValue F ℝ) (B : ℝ) (x : (markedShort g₂ g₃).Point) : Prop :=
  x = 0 ∨ B < v (markedX x)

theorem markedPointWindowConditions (v : AbsoluteValue F ℝ)
    (ultra : ∀ a b, v (a+b) ≤ max (v a) (v b))
    (B : ℝ) (hB : 1 ≤ B) (hg : v (g₂/4) ≤ B) (hc : v g₃ ≤ B)
    (D : Set (markedShort g₂ g₃).Point) (hn : 0 ∉ D) (hu : ∀ z ∈ D, v (markedX z) ≤ B) :
    (∀ x ∈ D, ¬ markedPointBad v B x) ∧
    (∀ x y : (markedShort g₂ g₃).Point, markedPointBad v B x → markedPointBad v B y → x-y ∉ D) := by
  have fixed (x : (markedShort g₂ g₃).Point) (hx : x ∈ D) : ¬ markedPointBad v B x := by
    rintro (rfl | h)
    · exact hn hx
    · exact (not_lt.mpr (hu x hx)) h
  refine ⟨fixed,?_⟩
  intro x y hx hy hxy
  rcases hy with rfl | hy
  · rw [sub_zero] at hxy
    exact fixed _ hxy hx
  rcases hx with rfl | hx
  · rw [zero_sub] at hxy
    have h := hu _ hxy
    have (markedShort g₂ g₃).Point : markedX (-y) = markedX y := by cases y <;> rfl
    rw [(markedShort g₂ g₃).Point] at h
    exact (not_lt.mpr h) hy
  have p := markedPointSeparation v ultra B hB hg hc y (x-y)
    (fun (markedShort g₂ g₃).Point => hn ((markedShort g₂ g₃).Point ▸ hxy)) (hu _ hxy)
  rw [add_sub_cancel] at p
  exact p.elim (fun h => (not_lt.mpr h) hy) (fun h => (not_lt.mpr h) hx)

theorem markedPointWindows (T : Set (markedShort g₂ g₃).Point) (hT : T.Finite) (hneg : ∀ x ∈ T, -x ∈ T)
    (A : (markedShort g₂ g₃).Point) (hA : addOrderOf A = 0) :
    ∃ (a : Fin 4 → (markedShort g₂ g₃).Point) (d : Fin 4 → Fin 4 → Fin 4 → Fin 4 → (markedShort g₂ g₃).Point) (D : Set (markedShort g₂ g₃).Point),
      D.Finite ∧ 0 ∉ D ∧ ∀ (v : AbsoluteValue F ℝ),
      (∀ u w, v (u+w) ≤ max (v u) (v w)) → ∀ B : ℝ, 1 ≤ B →
      v (g₂/4) ≤ B → v g₃ ≤ B → (∀ z ∈ D, v (markedX z) ≤ B) →
      let Bad := fun x : (markedShort g₂ g₃).Point => markedPointBad v B x
      (∀ x, ∃ i, clears T Bad (x-a i)) ∧
      (∀ i, clears T Bad (a i)) ∧
      (∀ i j k l, let (markedShort g₂ g₃).Point := d i j k l
        clears T Bad (a i-(markedShort g₂ g₃).Point) ∧ clears T Bad (a j-(markedShort g₂ g₃).Point) ∧ clears T Bad (a k-((markedShort g₂ g₃).Point+(markedShort g₂ g₃).Point))) ∧
      (∀ i j k x y, ∃ l, let (markedShort g₂ g₃).Point := d i j k l
        clears T Bad (x-(markedShort g₂ g₃).Point) ∧ clears T Bad (y-(markedShort g₂ g₃).Point) ∧ clears T Bad (x+y-((markedShort g₂ g₃).Point+(markedShort g₂ g₃).Point))) := by
  obtain ⟨a,d,D,hf,hn,pick⟩ := finite_windows T hT hneg A hA
  refine ⟨a,d,D,hf,hn,?_⟩
  intro v ultra B hB hg hc hu
  obtain ⟨fixed,sep⟩ := markedPointWindowConditions v ultra B hB hg hc D hn hu
  exact pick _ fixed sep

#print axioms markedPointWindows
end Q484.HeightFull
