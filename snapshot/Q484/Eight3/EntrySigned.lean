import Q484.Eight3.Combined
import Q484.Eight3.EntrySlope

namespace Q484.Signed
open Q484.Crystal

variable {L : Type*} [Field L]
local notation "M₂" => Matrix (Fin 2) (Fin 2) L

/-- Lines 3876–3935. The signed quantities are considered over the matrix field
for an arbitrary family of finite blocks. -/
theorem cm_entry_signed_family {I F : Type*} {ι : I → Type*}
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
    (l m : I → matrixField F T)
    (hl : ∀ i, l i ≠ 0) (hm : ∀ i, m i ≠ 0)
    {R : Type*} [Field R] (φ : R →+* L)
    {p : ℕ} [Fact p.Prime] (hp₂ : 2 < p)
    (aₚ : I → ℤ) (ha : ∀ i, (p : ℤ) ∣ aₚ i)
    (A₀ B₀ C₀ D₀ : I → R)
    (A' B' : I → matrixField F T) (hB' : ∀ i, (B' i : L) = φ (B₀ i))
    (tr : ∀ i, A₀ i + D₀ i = (aₚ i : R) / p)
    (det : ∀ i, A₀ i * D₀ i - B₀ i * C₀ i = 1 / (p : R))
    (irr : ∀ i, ∀ t : R, t ^ 2 - (aₚ i : R) / p * t + 1 / (p : R) ≠ 0) :
    let A := A'
    let B := B'
    let u := fun i => (p : matrixField F T) - ((aₚ i : matrixField F T) - 1)^2
    let w := fun i => 2 - (aₚ i : matrixField F T)
    let z := fun _ : I => (1 - (p : matrixField F T)) / p
    let y := fun j : I × Bool =>
      let i := j.1
      let c := if j.2 then signedSlope (A i) (B i) (w i) (z i)
        else signedSlope (A i) (B i) (u i) (w i)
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
      (if s then signedSlope (A i) (B i) (w i) (z i) else signedSlope (A i) (B i) (u i) (w i))
    ∀ {i j : I} {W : Submodule ℚ (ι i → ℚ)} {U : Submodule ℚ (ι j → ℚ)}
      {s t : Bool}, W ≠ ⊥ → U ≠ ⊥ →
      cmFormValue (cmColumns (Module.finBasis D (cmRationalExtension D W)))
        (slope i s) (q i) (H i) = 0 →
      cmFormValue (cmColumns (Module.finBasis D (cmRationalExtension D U)))
        (slope j t) (q j) (H j) = 0 →
      (⟨i,W,s⟩ : Σ k, Submodule ℚ (ι k → ℚ) × Bool) = ⟨j,U,t⟩ := by
  intro A B u w z
  obtain ⟨hu, hw, hB, hdet⟩ := cm_entry_slope_inputs φ
    (algebraMap (matrixField F T) L) hp₂ aₚ ha A₀ B₀ C₀ D₀ B' hB' tr det irr
  exact cm_all_family_conclusions (F := F) J P Q T hab act htr hd hne hp hq ht
    Y pull q H marks l m A B u w w z hl hm hu hw hB hdet

end Q484.Signed

