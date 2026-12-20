import Q484.JointCrystal.ManyDirectionNodeImage
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Crystal MvPolynomial
variable {I : Type} [Fintype I] [DecidableEq I] {D : ℕ}
    (p : MvPolynomial (Empty ⊕ Slots I) ℚ) (a : ManyNode I D)

theorem manyDirectionImageRange :
    Set.range (manyDirectionPoint p a) =
      Set.range (fun z : I × Fin 5 → Fin (D+1) =>
        fun j => eval (fun t => ((z t).val : ℚ)) (manyNodeDirectionMap p a j)) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨fun t => y t.1 t.2,funext (manyNodeDirectionMap_eval p a y)⟩
  · rintro ⟨z,rfl⟩
    exact ⟨fun s t => z (s,t),funext fun j => (manyNodeDirectionMap_eval p a (fun s t => z (s,t)) j).symm⟩

theorem manyDirectionImageIntegers :
    ∃ b : ℕ, 0 < b ∧ ∃ L : Option (Letter I) → MvPolynomial (I × Fin 5) ℤ,
      ∀ (y : ManyNode I D) j,
        (eval (fun t : I × Fin 5 => ((y t.1 t.2).val : ℤ)) (L j) : ℤ) =
          (b:ℚ) * manyDirectionPoint p a y j := by
  obtain ⟨b,L,hb,_,he⟩ := manyNodeDirection_clear p a
  refine ⟨b,hb,L,?_⟩
  intro y j
  rw [← he]
  generalize L j = q
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add q r hq hr => rw [map_add,Int.cast_add,hq,hr,map_add]
  | mul_X q i hq => rw [map_mul,Int.cast_mul,hq,map_mul]; simp [manyNaturalPoint]

#print axioms manyDirectionImageRange
#print axioms manyDirectionImageIntegers
end Q484.JointCrystal
