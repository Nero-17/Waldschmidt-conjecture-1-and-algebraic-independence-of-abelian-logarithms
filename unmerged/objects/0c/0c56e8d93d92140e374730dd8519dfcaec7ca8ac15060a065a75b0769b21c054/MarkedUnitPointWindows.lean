import Q484.HeightFull.MarkedUnitFiniteWindows
import Q484.HeightFull.MarkedUnitArchSeparation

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
    have e : markedX (-y) = markedX y := by cases y <;> rfl
    rw [e] at h
    exact (not_lt.mpr h) hy
  have p := markedPointSeparation v ultra B hB hg hc y (x-y)
    (fun e => hn (e ▸ hxy)) (hu _ hxy)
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
      (∀ i j k l, let e := d i j k l
        clears T Bad (a i-e) ∧ clears T Bad (a j-e) ∧ clears T Bad (a k-(e+e))) ∧
      (∀ i j k x y, ∃ l, let e := d i j k l
        clears T Bad (x-e) ∧ clears T Bad (y-e) ∧ clears T Bad (x+y-(e+e))) := by
  obtain ⟨a,d,D,hf,hn,pick⟩ := finite_windows T hT hneg A hA
  refine ⟨a,d,D,hf,hn,?_⟩
  intro v ultra B hB hg hc hu
  obtain ⟨fixed,sep⟩ := markedPointWindowConditions v ultra B hB hg hc D hn hu
  exact pick _ fixed sep

#print axioms markedPointWindows
theorem markedPointArchWindowConditions (v : AbsoluteValue F ℝ)
    
    (B : ℝ) (hB : 1 ≤ B) (hg : v (g₂/4) ≤ B) (hc : v g₃ ≤ B)
    (D : Set (markedShort g₂ g₃).Point) (hn : 0 ∉ D) (hu : ∀ z ∈ D, v (markedX z) ≤ B) :
    (∀ x ∈ D, ¬ markedPointBad v (100*B) x) ∧
    (∀ x y : (markedShort g₂ g₃).Point, markedPointBad v (100*B) x → markedPointBad v (100*B) y → x-y ∉ D) := by
  have fixed (x : (markedShort g₂ g₃).Point) (hx : x ∈ D) : ¬ markedPointBad v (100*B) x := by
    rintro (rfl | h)
    · exact hn hx
    · exact (not_lt.mpr ((hu x hx).trans (by linarith : B ≤ 100*B))) h
  refine ⟨fixed,?_⟩
  intro x y hx hy hxy
  rcases hy with rfl | hy
  · rw [sub_zero] at hxy
    exact fixed _ hxy hx
  rcases hx with rfl | hx
  · rw [zero_sub] at hxy
    have h := hu _ hxy
    have e : markedX (-y) = markedX y := by cases y <;> rfl
    rw [e] at h
    exact (not_lt.mpr (h.trans (by linarith : B ≤ 100*B))) hy
  have p := markedPointArchSeparation v B hB hg hc y (x-y)
    (fun e => hn (e ▸ hxy)) (hu _ hxy)
  rw [add_sub_cancel] at p
  exact p.elim (fun h => (not_lt.mpr h) hy) (fun h => (not_lt.mpr h) hx)

theorem markedPointArchWindows (T : Set (markedShort g₂ g₃).Point) (hT : T.Finite) (hneg : ∀ x ∈ T, -x ∈ T)
    (A : (markedShort g₂ g₃).Point) (hA : addOrderOf A = 0) :
    ∃ (a : Fin 4 → (markedShort g₂ g₃).Point) (d : Fin 4 → Fin 4 → Fin 4 → Fin 4 → (markedShort g₂ g₃).Point) (D : Set (markedShort g₂ g₃).Point),
      D.Finite ∧ 0 ∉ D ∧ ∀ (v : AbsoluteValue F ℝ),
       ∀ B : ℝ, 1 ≤ B →
      v (g₂/4) ≤ B → v g₃ ≤ B → (∀ z ∈ D, v (markedX z) ≤ B) →
      let Bad := fun x : (markedShort g₂ g₃).Point => markedPointBad v (100*B) x
      (∀ x, ∃ i, clears T Bad (x-a i)) ∧
      (∀ i, clears T Bad (a i)) ∧
      (∀ i j k l, let e := d i j k l
        clears T Bad (a i-e) ∧ clears T Bad (a j-e) ∧ clears T Bad (a k-(e+e))) ∧
      (∀ i j k x y, ∃ l, let e := d i j k l
        clears T Bad (x-e) ∧ clears T Bad (y-e) ∧ clears T Bad (x+y-(e+e))) := by
  obtain ⟨a,d,D,hf,hn,pick⟩ := finite_windows T hT hneg A hA
  refine ⟨a,d,D,hf,hn,?_⟩
  intro v B hB hg hc hu
  obtain ⟨fixed,sep⟩ := markedPointArchWindowConditions v B hB hg hc D hn hu
  exact pick _ fixed sep

#print axioms markedPointArchWindows
end Q484.HeightFull


