import Q484.Eight3.Rational
import Q484.Signed.Matrix

namespace Q484.Signed
universe u

theorem cm_nonempty_extension (K : Type u) [Field K] [Algebra ℚ K]
    {ι : Type*} [Fintype ι] (W : Submodule ℚ (ι → ℚ)) (hw : W ≠ ⊥) :
    Nonempty (Fin (Module.finrank K (cmRationalExtension K W))) := by
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  let y : cmRationalExtension K W :=
    ⟨_, (cmRationalExtension_mem K W x).mpr hx⟩
  have hy : y ≠ 0 := by
    intro he
    apply hne
    funext j
    apply (algebraMap ℚ K).injective
    rw [Pi.zero_apply,map_zero]
    exact congrArg (fun z : cmRationalExtension K W => z.val j) he
  letI : Nontrivial (cmRationalExtension K W) := ⟨⟨y,0,hy⟩⟩
  exact ⟨⟨0,Module.finrank_pos⟩⟩

theorem cm_signed_slope_injective {D K : Type*} [Field D] [Field K] [Algebra D K]
    (A B u v w z : D) (hu : u ≠ 0) (hw : w ≠ 0) (hB : B ≠ 0)
    (hdet : u * z - v * w ≠ 0) :
    Function.Injective (fun s : Bool => algebraMap D K
      (if s then signedSlope A B w z else signedSlope A B u v)) := by
  have h := signedSlope_ne A B u v w z hu hw hB hdet
  intro a b e
  have he := (algebraMap D K).injective e
  cases a <;> cases b
  · rfl
  · exact (h he).elim
  · exact (h he.symm).elim
  · rfl

end Q484.Signed

#print axioms Q484.Signed.cm_nonempty_extension

#print axioms Q484.Signed.cm_signed_slope_injective
