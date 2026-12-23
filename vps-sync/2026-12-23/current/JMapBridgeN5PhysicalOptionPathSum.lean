import N5ActualAlphabetTransport
import N5OrderedOptionExpansion

namespace Q484.Tensor
noncomputable section
open Q484.Compression Q484.Smooth Q484.Readout
open scoped Kronecker Classical
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

private def n5PhysicalHom {X Y Z : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (C : Matrix X Y ℂ) (R : Matrix Y X ℂ) (rc : R * C = 1) (cr : C * R = 1)
    (a : Y ≃ Z) : Matrix X X ℂ →ₐ[ℂ] Matrix Z Z ℂ := by
  let F : Matrix X X ℂ →ₗ[ℂ] Matrix Z Z ℂ :=
    { toFun := fun D => (R * D * C).submatrix a.symm a.symm
      map_add' := by
        intro D E
        rw [Matrix.mul_add,Matrix.add_mul]
        rfl
      map_smul' := by
        intro b D
        rw [Matrix.mul_smul,Matrix.smul_mul]
        rfl }
  refine AlgHom.ofLinearMap F ?_ ?_
  · change (R * (1 : Matrix X X ℂ) * C).submatrix a.symm a.symm = (1 : Matrix Z Z ℂ)
    rw [Matrix.mul_one,rc,Matrix.submatrix_one_equiv]
  · intro D E
    change (R * (D * E) * C).submatrix a.symm a.symm =
      (R * D * C).submatrix a.symm a.symm * (R * E * C).submatrix a.symm a.symm
    rw [Matrix.submatrix_mul_equiv]
    have step : R * D * C * (R * E * C) = R * (D * E) * C := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (R * D) C R,
        cr,Matrix.mul_one,Matrix.mul_assoc R D E]
    rw [step]

private theorem n5OrderedScalars {Z : Type} [Fintype Z] [DecidableEq Z]
    {s : ℕ} (b : Fin s → ℂ) (T : Fin s → Matrix Z Z ℂ) :
    (List.ofFn (fun i => b i • T i)).prod = (List.ofFn b).prod • (List.ofFn T).prod := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons,
      List.prod_cons,ih (fun i => b i.succ) (fun i => T i.succ),
      Matrix.smul_mul,Matrix.mul_smul,mul_smul]

private theorem n5PathExpansion {Z : Type} [Fintype Z] [DecidableEq Z] {s : ℕ}
    (count : Fin s → ℕ) (b : ∀ i, Option (Fin (count i)) → ℂ)
    (T : ∀ i, Option (Fin (count i)) → Matrix Z Z ℂ)
    (station : Fin s → Matrix Z Z ℂ)
    (hs : ∀ i, station i = ∑ j, b i j • T i j) :
    (List.ofFn station).prod =
      ∑ p : (∀ i, Option (Fin (count i))),
        (List.ofFn (fun i => b i (p i))).prod • (List.ofFn (fun i => T i (p i))).prod := by
  rw [funext hs,n5OrderedOptionProd count (fun i j => b i j • T i j)]
  exact Finset.sum_congr rfl fun p _ =>
    n5OrderedScalars (fun i => b i (p i)) (fun i => T i (p i))

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)

/- Q484Recovery093 to N5Precision. At the ordered station expansion, supply
count, hc, weight and the positionwise Ξ labels of each original word.
Replace corr, station and hs by the actual corrections and station identities
on this same u, and supply the actual endpoint maps out and input.
The all-none path keeps all corrections, including when no words are available. -/
theorem n5PhysicalOptionPathSum {O P : Type} {s R : ℕ}
    (count : Fin s → ℕ) (hc : ∀ i, count i ≤ 3 * R)
    (word : ∀ i, Fin (count i) → List Ξ) (weight : ∀ i, Fin (count i) → ℂ)
    (corr station : Fin s → Matrix X X ℂ)
    (hs : ∀ i, station i = corr i +
      ∑ j, weight i j • ((word i j).map u.data.1).prod)
    (out : Matrix O X ℂ) (input : Matrix X P ℂ) :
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
    let Z := Y × W × (Fin k → Fin N)
    let phys := fun M : Matrix X X ℂ => (u.R * M * u.C).submatrix a.symm a.symm
    let back := fun T : Matrix Z Z ℂ => u.C * T.submatrix a a * u.R
    let b := fun i (j : Option (Fin (count i))) => j.elim (1 : ℂ) (weight i)
    let T := fun i (j : Option (Fin (count i))) =>
      j.elim (phys (corr i)) (fun l => ((word i l).map B).prod)
    let Path := ∀ i, Option (Fin (count i))
    let path := fun p : Path => (List.ofFn (fun i => b i (p i))).prod •
      (List.ofFn (fun i => T i (p i))).prod
    (∀ i, Fintype.card (Option (Fin (count i))) ≤ 3 * R + 1) ∧
    (∀ i, T i none = phys (corr i) ∧ b i none = 1) ∧
    (∀ i j, word i j = [] → T i (some j) = 1) ∧
    (∀ i, phys (station i) = ∑ j, b i j • T i j) ∧
    path (fun _ => none) = (List.ofFn (fun i => phys (corr i))).prod ∧
    (s = 0 → ∀ p : Path, path p = 1) ∧
    phys (List.ofFn station).prod = ∑ p : Path, path p ∧
    back (∑ p : Path, path p) = (List.ofFn station).prod ∧
    out * back (∑ p : Path, path p) * input = out * (List.ofFn station).prod * input := by
  letI := u.finΛ
  letI := u.decΛ
  intro Y a v phase passive active B Z phys back b T Path path
  let F := n5PhysicalHom u.C u.R u.hrc u.hcr a
  obtain ⟨_,_,_,words,_⟩ := n5ActualAlphabetTransport u
  have step (i : Fin s) : phys (station i) = ∑ j, b i j • T i j := by
    change F (station i) = _
    rw [hs,map_add,map_sum,Fintype.sum_option]
    change F (corr i) + _ = (1 : ℂ) • phys (corr i) + _
    rw [one_smul]
    refine congrArg (fun M => phys (corr i) + M) (Finset.sum_congr rfl ?_)
    intro j _
    rw [map_smul]
    exact congrArg (fun M => weight i j • M) (words (word i j)).1
  have forward : phys (List.ofFn station).prod = ∑ p : Path, path p := by
    change F (List.ofFn station).prod = _
    rw [map_list_prod,List.map_ofFn]
    exact n5PathExpansion count b T (fun i => phys (station i)) step
  have recover : back (∑ p : Path, path p) = (List.ofFn station).prod := by
    rw [← forward]
    have undo (M : Matrix ((Y × W) × (Fin k → Fin N)) ((Y × W) × (Fin k → Fin N)) ℂ) :
        (M.submatrix a.symm a.symm).submatrix a a = M := by
      ext i j
      simp
    unfold back phys
    rw [undo,← Matrix.mul_assoc,← Matrix.mul_assoc,u.hcr,Matrix.one_mul,
      Matrix.mul_assoc,u.hcr,Matrix.mul_one]
  refine ⟨?_,fun i => ⟨rfl,rfl⟩,?_,step,?_,?_,forward,recover,?_⟩
  · intro i
    rw [Fintype.card_option,Fintype.card_fin]
    exact Nat.add_le_add_right (hc i) 1
  · intro i j hj
    change ((word i j).map B).prod = 1
    rw [hj,List.map_nil,List.prod_nil]
  · change (List.ofFn (fun _ : Fin s => (1 : ℂ))).prod •
      (List.ofFn (fun i => phys (corr i))).prod = _
    simp [List.ofFn_const,List.prod_replicate]
  · intro h p
    have empty {A : Type} (f : Fin s → A) : List.ofFn f = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [List.length_ofFn,h]
    dsimp only [path]
    rw [empty,empty,List.prod_nil,List.prod_nil,one_smul]
  · rw [recover]

#print axioms n5PhysicalOptionPathSum
end
end Q484.Tensor
