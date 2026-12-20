import Q484.HeightFull.MarkedUnitFiniteWindows
import Q484.HeightFull.MarkedUnitSeparation

namespace Q484.HeightFull
open Q484.Height.MarkedUnit
open scoped Classical
variable {F : Type} [Field F] [CharZero F] {g₂ g₃ : F}
local notation "E" => (markedShort g₂ g₃).Point

def markedPointBad (v : AbsoluteValue F ℝ) (B : ℝ) (x : E) : Prop :=
  x = 0 ∨ B < v (markedX x)

theorem markedPointWindowConditions (v : AbsoluteValue F ℝ)
    (ultra : ∀ a b, v (a+b) ≤ max (v a) (v b))
    (B : ℝ) (hB : 1 ≤ B) (hg : v (g₂/4) ≤ B) (hc : v g₃ ≤ B)
    (D : Set E) (hn : 0 ∉ D) (hu : ∀ z ∈ D, v (markedX z) ≤ B) :
    (∀ x ∈ D, ¬ markedPointBad v B x) ∧
    (∀ x y : E, markedPointBad v B x → markedPointBad v B y → x-y ∉ D) := by
  have fixed (x : E) (hx : x ∈ D) : ¬ markedPointBad v B x := by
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

theorem markedPointWindows (T : Set E) (hT : T.Finite) (hneg : ∀ x ∈ T, -x ∈ T)
    (A : E) (hA : addOrderOf A = 0) :
    ∃ (a : Fin 4 → E) (d : Fin 4 → Fin 4 → Fin 4 → Fin 4 → E) (D : Set E),
      D.Finite ∧ 0 ∉ D ∧ ∀ (v : AbsoluteValue F ℝ),
      (∀ u w, v (u+w) ≤ max (v u) (v w)) → ∀ B : ℝ, 1 ≤ B →
      v (g₂/4) ≤ B → v g₃ ≤ B → (∀ z ∈ D, v (markedX z) ≤ B) →
      let Bad := fun x : E => markedPointBad v B x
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
end Q484.HeightFull
