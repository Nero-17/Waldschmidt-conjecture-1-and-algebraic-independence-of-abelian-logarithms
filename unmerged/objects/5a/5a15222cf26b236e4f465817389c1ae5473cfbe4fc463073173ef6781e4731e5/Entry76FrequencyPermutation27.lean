import Q484.Katz.Entry76FrequencyCorrection26
namespace Q484.Katz
open Matrix

def jinPerm27 {I R : Type} [DecidableEq I] [Zero R] [One R]
    (e : Equiv.Perm I) : Matrix I I R :=
  Matrix.of fun i j => if j = e i then 1 else 0

theorem jinPermLeft27 {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    (e : Equiv.Perm I) (C : Matrix I I R) (i j : I) :
    (jinPerm27 (R := R) e * C) i j = C (e i) j := by
  simp [Matrix.mul_apply, jinPerm27, ite_mul]

theorem jinPermRight27 {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    (e : Equiv.Perm I) (C : Matrix I I R) (i j : I) :
    (C * jinPerm27 (R := R) e.symm) i j = C i (e j) := by
  have h : ∀ k : I, j = e.symm k ↔ k = e j := by
    intro k
    constructor
    · intro h
      rw [h, e.apply_symm_apply]
    · intro h
      rw [h, e.symm_apply_apply]
  simp [Matrix.mul_apply, jinPerm27, h, mul_ite]

theorem jinFrequencyPermutation27 {V U I K M R : Type} [CommRing R]
    [Fintype I] [DecidableEq I]
    (S : V → Type) [∀ v, CommRing (S v)]
    (σ : ∀ v, R →+* S v) (x : ∀ v, M → S v)
    (C : Matrix I I R) (e : V → Equiv.Perm I)
    (op : V → U → Matrix K I (MvPolynomial M R))
    (L Dstar : ∀ v, U → Matrix K I (S v)) :
    ∀ (v : V) (u : U),
      let D := (op v u).map (MvPolynomial.eval₂Hom (σ v) (x v))
      let Cv : Matrix I I R := Matrix.of fun i j => C (e v i) (e v j)
      L v u - Dstar v u + D * (1 - Cv.map (σ v)) =
        L v u - Dstar v u + D * (jinPerm27 (R := R) (e v)).map (σ v) *
          (1 - C.map (σ v)) * (jinPerm27 (R := R) (e v).symm).map (σ v) := by
  intro v u
  have hCv : (Matrix.of fun i j => C (e v i) (e v j)) =
      jinPerm27 (R := R) (e v) * C * jinPerm27 (R := R) (e v).symm := by
    ext i j
    rw [jinPermRight27, jinPermLeft27] <;> rfl
  have hinv (w : V) : jinPerm27 (R := R) (e w) * jinPerm27 (R := R) (e w).symm = 1 := by
    ext i j
    rw [jinPermLeft27]
    simp [jinPerm27, Matrix.one_apply, eq_comm]
  dsimp only
  rw [hCv]
  exact jinFrequencyCorrection26 S σ x C
    (fun w => jinPerm27 (R := R) (e w)) (fun w => jinPerm27 (R := R) (e w).symm)
    hinv op L Dstar v u

#print axioms jinFrequencyPermutation27
end Q484.Katz
