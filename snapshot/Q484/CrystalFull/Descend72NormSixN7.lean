import Q484.CrystalFull.Descend72NormMinorN7
import Q484.CrystalFull.Descend72NormCramerN7

namespace Q484.CrystalFull
open IsLocalRing Matrix

def descend72NormRowN7 {R : Type*} [CommRing R] (x y : R) : Fin 6 → R :=
  ![1, x, y, x ^ 2, x * y, x ^ 3]

private theorem mapNormRowSixN7 {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x y : R) (j : Fin 6) :
    f (descend72NormRowN7 x y j) = descend72NormRowN7 (f x) (f y) j := by
  fin_cases j <;> simp [descend72NormRowN7]

theorem descend72NormSixN7 {R K P : Type*} [CommRing R] [IsLocalRing R] [Field K]
    (i : R →+* K) (inj : Function.Injective i) (X Y b : P → R)
    (ind : LinearIndependent (ResidueField R)
      (descend72NormFunctionsN7 (residue R ∘ X) (residue R ∘ Y)))
    (c : Fin 6 → K)
    (eq : ∀ p, ∑ j, descend72NormRowN7 (i (X p)) (i (Y p)) j * c j = i (b p)) :
    ∃ (p : Fin 6 → P) (y : Fin 6 → R), Function.Injective p ∧
      ((Matrix.of fun r j => descend72NormRowN7 (X (p r)) (Y (p r)) j).map
        (residue R)).det ≠ 0 ∧
      i ∘ y = c ∧
      (∀ q, ∑ j, descend72NormRowN7 (X q) (Y q) j * y j = b q) ∧
      ∀ q, ∑ j, descend72NormRowN7 (residue R (X q)) (residue R (Y q)) j *
        residue R (y j) = residue R (b q) := by
  obtain ⟨p, hp, hd⟩ := descend72NormMinorN7 _ _ ind
  let A : Matrix (Fin 6) (Fin 6) R :=
    Matrix.of fun r j => descend72NormRowN7 (X (p r)) (Y (p r)) j
  have ha : (A.map (residue R)).det ≠ 0 := by
    have he : A.map (residue R) = Matrix.of fun r j =>
        descend72NormFunctionsN7 (residue R ∘ X) (residue R ∘ Y) j (p r) := by
      ext r j
      simp only [A, Matrix.map_apply, Matrix.of_apply, mapNormRowSixN7]
      fin_cases j <;> rfl
    rw [he]
    exact hd
  have hx : (A.map i).mulVec c = i ∘ (b ∘ p) := by
    funext r
    simpa only [Matrix.mulVec, dotProduct, A, Matrix.map_apply, Matrix.of_apply,
      Function.comp_apply, mapNormRowSixN7] using eq (p r)
  obtain ⟨y, hy, _, _⟩ := descend72NormCramerN7 i A (b ∘ p) c ha hx
  have integral (q : P) : ∑ j, descend72NormRowN7 (X q) (Y q) j * y j = b q := by
    apply inj
    rw [map_sum]
    have hc (j : Fin 6) : i (y j) = c j := congrFun hy j
    simp only [map_mul, mapNormRowSixN7, hc]
    exact eq q
  refine ⟨p, y, hp, ha, hy, integral, ?_⟩
  intro q
  simpa only [map_sum, map_mul, mapNormRowSixN7] using congrArg (residue R) (integral q)

#print axioms descend72NormSixN7
end Q484.CrystalFull
