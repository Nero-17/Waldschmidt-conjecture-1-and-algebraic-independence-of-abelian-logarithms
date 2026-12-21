import Q484.Katz.Entry76FrequencyPermutation27
namespace Q484.Katz

theorem jinFrequencyTag27 {V U I J K M R : Type} [CommRing R]
    [Fintype I] [DecidableEq I]
    (S : V → Type) [∀ v, CommRing (S v)]
    (σ : ∀ v, R →+* S v) (x : ∀ v, M → S v)
    (C : Matrix J J R) (tag : V → I ≃ J) (slot : I ≃ J)
    (op : V → U → Matrix K I (MvPolynomial M R))
    (L Dstar : ∀ v, U → Matrix K I (S v)) :
    ∀ (v : V) (u : U),
      let D := (op v u).map (MvPolynomial.eval₂Hom (σ v) (x v))
      let Cv : Matrix I I R := Matrix.of fun i j => C (tag v i) (tag v j)
      let C₀ : Matrix I I R := Matrix.of fun i j => C (slot i) (slot j)
      let e := (tag v).trans slot.symm
      L v u - Dstar v u + D * (1 - Cv.map (σ v)) =
        L v u - Dstar v u + D * (jinPerm27 (R := R) e).map (σ v) *
          (1 - C₀.map (σ v)) * (jinPerm27 (R := R) e.symm).map (σ v) := by
  intro v u
  have h := jinFrequencyPermutation27 S σ x
    (Matrix.of fun i j => C (slot i) (slot j))
    (fun w => (tag w).trans slot.symm) op L Dstar v u
  simpa only [Matrix.of_apply, Equiv.trans_apply, Equiv.apply_symm_apply] using h

#print axioms jinFrequencyTag27
end Q484.Katz
