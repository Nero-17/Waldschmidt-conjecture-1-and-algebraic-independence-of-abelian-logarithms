import Q484.Eight3.Assembly
import Q484.Eight3.SignedInput
import Q484.Signed.CMTriple

namespace Q484.Signed
open Q484.Crystal

variable {L : Type*} [Field L]
local notation "M₂" => Matrix (Fin 2) (Fin 2) L

/-- Lines 3876–3935. The signed quantities are considered over the matrix field
for an arbitrary family of finite blocks. -/
theorem cm_all_family_conclusions {I F : Type*} {ι : I → Type*}
    [Field F] [Algebra F L] [CharZero L] [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    [∀ i, Nonempty (ι i)]
    (J P Q T : M₂) {a b : L} (hab : a ≠ b)
    (act : J * !![a,0;0,b] = !![a,0;0,b] * J ∨ J * !![a,0;0,b] = !![b,0;0,a] * J)
    (htr : J.trace ∈ (⊥ : IntermediateField F L))
    (hd : J.det ∈ (⊥ : IntermediateField F L)) (hne : J.det ≠ 0)
    (hp : P ∈ cmMatrices (⊥ : IntermediateField F L).toSubfield)
    (hq : Q ∈ cmMatrices (⊥ : IntermediateField F L).toSubfield)
    (ht : T = Q * J * P)
    (Y : I → M₂)
    (pull : ∀ i, ∃ A B : (Matrix (Fin 2) (Fin 2) F)ˣ,
      (algebraMap F L).mapMatrix A.val * T = Y i * (algebraMap F L).mapMatrix B.val)
    (q : ∀ i, ι i → L) (H : ∀ i, Sym2 (ι i) → L)
    (marks : ∀ s : Finset I, AlgebraicIndependent F
      (fun z : Σ i : ↥s, ι i.val ⊕ Sym2 (ι i.val) =>
        Sum.elim (q z.1.val) (H z.1.val) z.2))
    (l m A B u v w z : I → matrixField F T)
    (hl : ∀ i, l i ≠ 0) (hm : ∀ i, m i ≠ 0)
    (hu : ∀ i, u i ≠ 0) (hw : ∀ i, w i ≠ 0) (hB : ∀ i, B i ≠ 0)
    (hdet : ∀ i, u i * z i - v i * w i ≠ 0) :
    let y := fun j : I × Bool =>
      let i := j.1
      let c := if j.2 then signedSlope (A i) (B i) (w i) (z i)
        else signedSlope (A i) (B i) (u i) (v i)
      ((l i : L) • ((Matrix.of fun a b => H i s(a,b)) +
        (c : L) • Matrix.vecMulVec (q i) (q i))).det / (m i : L) ^ 2
    (∃ r : Option (I × Bool), AlgebraicIndependent (matrixField F T)
      (fun j : {j : I × Bool // some j ≠ r} => y j.val)) ∧
    Set.Subsingleton {j | y j = 0} ∧
    (∀ i, matrixField F (Y i) = matrixField F T) ∧
    (let E := algebraicClosure (matrixField F T) L;
    ∀ {i j : I} {W : Submodule E (ι i → E)} {U : Submodule E (ι j → E)}
      [Nonempty (Fin (Module.finrank E W))] [Nonempty (Fin (Module.finrank E U))]
      {c d : E},
      cmFormValue (cmColumns (Module.finBasis E W)) c (q i) (H i) = 0 →
      cmFormValue (cmColumns (Module.finBasis E U)) d (q j) (H j) = 0 →
      (⟨i,W,c⟩ : Σ k, Submodule E (ι k → E) × E) = ⟨j,U,d⟩) ∧
    let D := matrixField F T
    let slope := fun (i : I) (s : Bool) => algebraMap D D
      (if s then signedSlope (A i) (B i) (w i) (z i) else signedSlope (A i) (B i) (u i) (v i))
    ∀ {i j : I} {W : Submodule ℚ (ι i → ℚ)} {U : Submodule ℚ (ι j → ℚ)}
      {s t : Bool}, W ≠ ⊥ → U ≠ ⊥ →
      cmFormValue (cmColumns (Module.finBasis D (cmRationalExtension D W)))
        (slope i s) (q i) (H i) = 0 →
      cmFormValue (cmColumns (Module.finBasis D (cmRationalExtension D U)))
        (slope j t) (q j) (H j) = 0 →
      (⟨i,W,s⟩ : Σ k, Submodule ℚ (ι k → ℚ) × Bool) = ⟨j,U,t⟩ := by
  intro y
  obtain ⟨hi,hz,hc,htp⟩ := cm_signed_and_triples_of_frobenius (F := F)
    J P Q T hab act htr hd hne hp hq ht Y pull q H marks l m A B u v w z hl hm hu hw hB hdet
  refine ⟨hi,hz,hc,htp,?_⟩
  intro D slope i j W U s t hw' hu' hW hU
  have hk := cm_frobenius_trdeg F J P Q T hab act htr hd hne hp hq ht
  letI := cm_nonempty_extension D W hw'
  letI := cm_nonempty_extension D U hu'
  exact cm_rational_signed_unique D q H marks hk slope
    (fun k => cm_signed_slope_injective (K := D) (A k) (B k) (u k) (v k) (w k) (z k)
      (hu k) (hw k) (hB k) (hdet k)) hW hU

end Q484.Signed


#print axioms Q484.Signed.cm_all_family_conclusions
