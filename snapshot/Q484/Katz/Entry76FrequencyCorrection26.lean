import Q484.Katz.Entry76CommonCorrection26
namespace Q484.Katz
open Matrix
open scoped Classical
theorem jinFrequencyCorrection26 {V U I J K M R : Type} [CommRing R]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (S : V → Type) [∀ v, CommRing (S v)]
    (σ : ∀ v, R →+* S v) (x : ∀ v, M → S v)
    (C : Matrix J J R) (P : V → Matrix I J R) (Q : V → Matrix J I R)
    (hPQ : ∀ v, P v * Q v = 1)
    (op : V → U → Matrix K I (MvPolynomial M R))
    (L Dstar : ∀ v, U → Matrix K I (S v)) :
    ∀ (v : V) (u : U),
      let D := (op v u).map (MvPolynomial.eval₂Hom (σ v) (x v))
      let Cv := P v * C * Q v
      L v u - Dstar v u + D * (1 - Cv.map (σ v)) =
        L v u - Dstar v u + D * (P v).map (σ v) *
          (1 - C.map (σ v)) * (Q v).map (σ v) := by
  intro v u
  dsimp only
  have mulMap {A B T : Type} [Fintype B] (a : Matrix A B R) (b : Matrix B T R) :
      (a * b).map (σ v) = a.map (σ v) * b.map (σ v) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  have inv : (P v).map (σ v) * (Q v).map (σ v) = 1 := by
    rw [← mulMap, hPQ v]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply,hij]
  rw [mulMap (P v * C) (Q v), mulMap (P v) C]
  exact jinCommonCorrection26 (F := Unit) (C.map (σ v))
    (fun _ => (P v).map (σ v)) (fun _ => (Q v).map (σ v)) (fun _ => inv)
    (fun _ _ => (op v u).map (MvPolynomial.eval₂Hom (σ v) (x v)))
    (fun _ => L v u) (fun _ => Dstar v u) ()
#print axioms jinFrequencyCorrection26
end Q484.Katz
