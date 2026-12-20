import Q484.HeightFull.MarkedUnitSeparatedWindow

namespace Q484.Height.MarkedUnit
variable {G : Type*} [AddCommGroup G]

theorem fixed_window (T : Set G) (hT : T.Finite) (hneg : ∀ x ∈ T, -x ∈ T)
    (A : G) (hA : addOrderOf A = 0) :
    ∃ (a : Fin 4 → G) (d : Fin 4 → Fin 4 → Fin 4 → Fin 4 → G),
      Separated T a ∧ (∀ i, a i ∉ T) ∧
      ∀ i j k, Separated T (d i j k) ∧
        Separated T (fun l => d i j k l + d i j k l) ∧
        ∀ l, a i - d i j k l ∉ T ∧ a j - d i j k l ∉ T ∧
          a k - (d i j k l + d i j k l) ∉ T := by
  obtain ⟨r,_,ha,_,havoid⟩ := separated_window T hT A hA 0 0 0
  let a := fun i : Fin 4 => ((i.val+1)*r) • A
  have haux := fun i j k => separated_window T hT A hA (a i) (a j) (a k)
  choose s hs using haux
  refine ⟨a,fun i j k l => ((l.val+1)*s i j k) • A,ha,?_,fun i j k => (hs i j k).2⟩
  intro i hi
  apply (havoid i).1
  rw [zero_sub]
  exact hneg _ hi

theorem fixed_window_double (T : Set G) (hT : T.Finite) (hneg : ∀ x ∈ T, -x ∈ T)
    (A : G) (hA : addOrderOf A = 0) :
    ∃ (a : Fin 4 → G) (d : Fin 4 → Fin 4 → Fin 4 → Fin 4 → G),
      Separated T a ∧ Separated T (fun k => a k + a k) ∧ (∀ i, a i ∉ T) ∧
      ∀ i j k, Separated T (d i j k) ∧
        Separated T (fun l => d i j k l + d i j k l) ∧
        ∀ l, a i - d i j k l ∉ T ∧ a j - d i j k l ∉ T ∧
          a k - (d i j k l + d i j k l) ∉ T := by
  obtain ⟨r,_,ha,ha₂,havoid⟩ := separated_window T hT A hA 0 0 0
  let a := fun i : Fin 4 => ((i.val+1)*r) • A
  have haux := fun i j k => separated_window T hT A hA (a i) (a j) (a k)
  choose s hs using haux
  refine ⟨a,fun i j k l => ((l.val+1)*s i j k) • A,ha,ha₂,?_,fun i j k => (hs i j k).2⟩
  intro i hi
  apply (havoid i).1
  rw [zero_sub]
  exact hneg _ hi

#print axioms fixed_window_double
#print axioms fixed_window
end Q484.Height.MarkedUnit

