import Q484.Height.MarkMod

namespace Q484.Height
open Q484.Crystal Q484.Readout Matrix

variable {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]

def rankStopRationalAct (fst snd : J → I) (e m : ℤ) (b : MarkIndex I J → ℤ)
    (w : Col I J → ℤ) : Col I J → ℤ
  | .log i t => m * (w (.log i t) - w .scalar * b (.inl (i,t)))
  | .center j => m * (w (.center j) - w .scalar * b (.inr j)) +
      e * (w (.log (fst j) 0) * b (.inl (snd j,1)) -
        w (.log (fst j) 1) * b (.inl (snd j,0)))
  | a => m * w a

def rankStopRationalMatrix (fst snd : J → I) (e m : ℤ) (b : MarkIndex I J → ℤ) :
    Matrix (Col I J) (Col I J) ℤ :=
  Matrix.of fun a y => rankStopRationalAct fst snd e m b (Pi.single y 1) a

theorem rankStopRationalMatrix_cast (K : Type*) [Field K] (fst snd : J → I)
    (e m : ℤ) (hm : (m : K) ≠ 0) (b : MarkIndex I J → ℤ) :
    (rankStopRationalMatrix fst snd e m b).map (Int.castRingHom K) =
      (m:K) • markFieldMatrix fst snd ((e:K)/(m:K)) 1
        (fun i => ((b (.inl (i,0)) : K), (b (.inl (i,1)) : K)))
        (fun j => (b (.inr j) : K)) := by
  have cast_single (y a : Col I J) :
      ((Pi.single y 1 : Col I J → ℤ) a : K) = (Pi.single y 1 : Col I J → K) a := by
    simp [Pi.single_apply]
  ext a y
  rw [rankStopRationalMatrix, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, markFieldMatrix, LinearMap.toMatrix'_apply]
  cases a with
  | log i t => fin_cases t <;> simp [rankStopRationalAct, markFieldLinear, markFieldAct, cast_single]
  | center j =>
    simp [rankStopRationalAct, markFieldLinear, markFieldAct, cast_single]
    field_simp <;> ring
  | scalar => simp [rankStopRationalAct, markFieldLinear, markFieldAct, cast_single]
  | fixed => simp [rankStopRationalAct, markFieldLinear, markFieldAct, cast_single]
  | moving => simp [rankStopRationalAct, markFieldLinear, markFieldAct, cast_single]

#print axioms rankStopRationalMatrix_cast
end Q484.Height
