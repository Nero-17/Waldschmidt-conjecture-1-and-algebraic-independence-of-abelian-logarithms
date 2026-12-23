import Q484.Compression.AssembleBox
import Q484.Compression.BoxAlphabet

namespace Q484.Tensor
noncomputable section
open Q484.Compression Q484.Smooth Q484.Readout
open scoped Kronecker Classical
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

private theorem n5WordConjugate {Ξ X Y Z : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (C : Matrix X Y ℂ) (R : Matrix Y X ℂ) (rc : R * C = 1) (cr : C * R = 1)
    (e : Y ≃ Z) (A : Ξ → Matrix X X ℂ) (B : Ξ → Matrix Z Z ℂ)
    (letter : ∀ j, (R * A j * C).submatrix e.symm e.symm = B j) :
    (∀ w : List Ξ, (R * (w.map A).prod * C).submatrix e.symm e.symm = (w.map B).prod ∧
      C * (w.map B).prod.submatrix e e * R = (w.map A).prod) ∧
    ∀ j l, C * (B j * B l).submatrix e e * R = A j * A l := by
  have forward (w : List Ξ) :
      (R * (w.map A).prod * C).submatrix e.symm e.symm = (w.map B).prod := by
    induction w with
    | nil => simp only [List.map_nil,List.prod_nil,Matrix.mul_one,rc,Matrix.submatrix_one_equiv]
    | cons j w ih =>
      rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,← letter j,← ih,
        Matrix.submatrix_mul_equiv]
      have step (D : Matrix X X ℂ) :
          R * A j * C * (R * D * C) = R * (A j * D) * C := by
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (R * A j) C R,
          cr,Matrix.mul_one,Matrix.mul_assoc R (A j) D]
      rw [step]
  have back (w : List Ξ) : C * (w.map B).prod.submatrix e e * R = (w.map A).prod := by
    rw [← forward w]
    have cancel (D : Matrix Y Y ℂ) : (D.submatrix e.symm e.symm).submatrix e e = D := by
      ext i j
      simp
    rw [cancel,← Matrix.mul_assoc,← Matrix.mul_assoc,cr,Matrix.one_mul,
      Matrix.mul_assoc,cr,Matrix.mul_one]
  refine ⟨fun w => ⟨forward w,back w⟩,?_⟩
  intro j l
  simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Matrix.mul_one]
    using back [j,l]

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)

theorem n5ActualAlphabetTransport :
    letI := u.finΛ
    letI := u.decΛ
    let Y := RetainedBox full m J × (↥full → u.Λ)
    let a := Equiv.prodAssoc Y W (Fin k → Fin N)
    let v := fun w b (t : ↥full → u.Λ) => atomPhase full (gridLabelA full u.v₀)
      (gridLabelB full u.B₀) (u.Δ w b) (u.proper w b)
      (u.scalar w b (fun r => (u.e (t r)).1)) t
    let phase := fun j s i w => ∑ b, (u.x j s i w b : ℂ) • v w b
    let passive := fun B : Matrix (W × (Fin k → Fin N)) (W × (Fin k → Fin N)) ℂ =>
      (1 : Matrix Y Y ℂ) ⊗ₖ B
    let active := fun j s => Matrix.blockDiagonal (fun p : W × (Fin k → Fin N) =>
      labelAction full m J (phase j s p.2 p.1))
    let B := fun j => Sum.elim passive (active j) (u.letter j)
    let reindex := fun j => (u.R * u.data.1 j * u.C).submatrix a.symm a.symm
    (∀ j b, u.letter j = .inl b → reindex j = passive b) ∧
    (∀ j s, u.letter j = .inr s → reindex j = active j s) ∧
    (∀ j, reindex j = B j) ∧
    (∀ w : List Ξ, (u.R * (w.map u.data.1).prod * u.C).submatrix a.symm a.symm =
        (w.map B).prod ∧
      u.C * (w.map B).prod.submatrix a a * u.R = (w.map u.data.1).prod) ∧
    ∀ j l, u.C * (B j * B l).submatrix a a * u.R = u.data.1 j * u.data.1 l := by
  letI := u.finΛ
  letI := u.decΛ
  intro Y a v phase passive active B reindex
  let e := Equiv.refl (Y × W × (Fin k → Fin N))
  have raw (j : Ξ) : u.R * u.data.1 j * u.C =
      boxAlphabet N (fun s i => spectatorAction W (labelAction full m J)
        (phase j s i)) (u.letter j) := by
    change u.R * u.U₀ j * u.C = _
    have spec : u.U₀ j = u.C * boxAlphabet N
        (fun s i => spectatorAction W (labelAction full m J) (phase j s i))
        (u.letter j) * u.R := u.U₀_eq j
    rw [spec]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,u.hrc,Matrix.one_mul,
      Matrix.mul_assoc,u.hrc,Matrix.mul_one]
  have left (j : Ξ) (b) (h : u.letter j = .inl b) : reindex j = passive b := by
    unfold reindex
    rw [raw,h]
    exact box_passive e (labelAction full m J) (phase j) b
  have right (j : Ξ) (s) (h : u.letter j = .inr s) : reindex j = active j s := by
    unfold reindex
    rw [raw,h]
    exact box_active e (labelAction full m J) (phase j) s
  have each (j : Ξ) : reindex j = B j := by
    unfold B
    cases h : u.letter j with
    | inl b => exact left j b h
    | inr s => exact right j s h
  exact ⟨left,right,each,n5WordConjugate u.C u.R u.hrc u.hcr a u.data.1 B each⟩

#print axioms n5ActualAlphabetTransport
end
end Q484.Tensor
