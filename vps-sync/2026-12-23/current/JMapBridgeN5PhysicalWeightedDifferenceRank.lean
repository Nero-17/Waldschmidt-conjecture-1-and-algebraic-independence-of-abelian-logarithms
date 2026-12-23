import N5ActualAlphabetTransport
namespace Q484.Tensor
noncomputable section
open Q484.Compression Q484.Smooth Q484.Readout
open scoped Kronecker Classical
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

private theorem weightedWord {Ξ X Y Z : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (C : Matrix X Y ℂ) (R : Matrix Y X ℂ) (rc : R * C = 1) (cr : C * R = 1)
    (e : Y ≃ Z) (A : Ξ → Matrix X X ℂ) (B : Ξ → Matrix Z Z ℂ)
    (letter : ∀ j, (R * A j * C).submatrix e.symm e.symm = B j) :
    ∀ w : List Ξ, (R * (w.map A).prod * C).submatrix e.symm e.symm = (w.map B).prod := by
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
  exact forward

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)

-- Recovery101 → N5Precision 须用原修正矩阵、路径枚举与权重实例化 Z、path、c、b，
-- 并另证修正字母差的来源；本引理仅消去物理重标造成的秩差。
theorem n5PhysicalWeightedDifferenceRank {ι : Type} (S : Finset ι)
    (path : ι → List Ξ) (Z : Ξ → Matrix X X ℂ) (c b : ι → ℂ) :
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

    let T := fun j => (u.R * Z j * u.C).submatrix a.symm a.symm
    let L := (∑ i ∈ S, c i • ((path i).map Z).prod) -
      (∑ i ∈ S, b i • ((path i).map u.data.1).prod)
    let P := (∑ i ∈ S, c i • ((path i).map T).prod) -
      (∑ i ∈ S, b i • ((path i).map B).prod)
    L.rank = P.rank ∧ (S = ∅ → L = 0 ∧ P = 0) ∧
      (∀ i, path i = [] → ((path i).map T).prod = 1 ∧ ((path i).map B).prod = 1) := by
  letI := u.finΛ
  letI := u.decΛ
  intro Y a v phase passive active B T L P
  have actual := n5ActualAlphabetTransport u
  have orig (w : List Ξ) :
      (u.R * (w.map u.data.1).prod * u.C).submatrix a.symm a.symm = (w.map B).prod :=
    (actual.2.2.2.1 w).1
  have repl := weightedWord u.C u.R u.hrc u.hcr a Z T (fun _ => rfl)
  have eq : (u.R * L * u.C).submatrix a.symm a.symm = P := by
    unfold L P
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, ← orig, ← repl]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply]
  have inv : u.C * P.submatrix a a * u.R = L := by
    rw [← eq]
    have h : ((u.R * L * u.C).submatrix a.symm a.symm).submatrix a a = u.R * L * u.C := by
      ext i j
      simp
    rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, u.hcr, Matrix.one_mul,
      Matrix.mul_assoc, u.hcr, Matrix.mul_one]
  refine ⟨le_antisymm ?_ ?_, ?_, ?_⟩
  · calc
      L.rank = (u.C * P.submatrix a a * u.R).rank := congrArg Matrix.rank inv.symm
      _ ≤ (u.C * P.submatrix a a).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (P.submatrix a a).rank := Matrix.rank_mul_le_right _ _
      _ = P.rank := Matrix.rank_submatrix _ _ _
  · rw [← eq, Matrix.rank_submatrix]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · intro h
    simp [L, P, h]
  · intro i h
    simp [h]

#print axioms n5PhysicalWeightedDifferenceRank
end
end Q484.Tensor
