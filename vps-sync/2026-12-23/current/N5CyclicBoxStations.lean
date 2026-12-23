import N5SingleRegisterInside
import N5TwoBoxCouplings
import Q484.Smooth.ShiftLetters

namespace Q484.Tensor
open Q484.Compression Q484.Corners Q484.Smooth
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 8192

variable {k N : ℕ} [NeZero N]

def n5ColumnCycle (N : ℕ) [NeZero N] (b : ℤ) : Equiv.Perm (Fin N) where
  toFun i := cyclicIndex i (-b)
  invFun i := cyclicIndex i b
  left_inv i := by simpa only [neg_neg] using cyclicIndex_cancel i (-b)
  right_inv i := cyclicIndex_cancel i b

private theorem n5CyclicSinglePerm (r : Fin k) (b : ℤ) :
    n5SinglePerm r (n5ColumnCycle N b) = shiftLetters N (-(Pi.single r b : Fin k → ℤ)) := by
  apply Equiv.ext
  intro x
  funext t
  change (if t = r then cyclicIndex (x t) (-b) else x t) =
    cyclicIndex (x t) (-((Pi.single r b : Fin k → ℤ) t))
  by_cases h : t = r
  · rw [ite_eq_left h,h,Pi.single_eq_same]
  · rw [ite_eq_right h,Pi.single_eq_of_ne h,neg_zero]
    apply Fin.ext
    change (x t).val = ((((x t).val : ℤ) + 0) % (N : ℤ)).toNat
    rw [add_zero,Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_natCast]

private theorem n5CyclicMatrixEntry (b : ℤ) (c : ℂ) (side : ℕ) (i j : Fin N) :
    n5SingleMatrix (n5ColumnCycle N b) side c i j =
      if i.val / side = j.val / side then c * cyclicShift N b i j else 0 := by
  have hit : i = n5ColumnCycle N b j ↔ cyclicIndex i b = j :=
    (n5ColumnCycle N b).symm.eq_symm_apply
  by_cases h : cyclicIndex i b = j
  · simp [n5SingleMatrix,cyclicShift,hit,h]
  · simp [n5SingleMatrix,cyclicShift,hit,h]

/-- Keep an entry of the scaled tensor precisely when all box labels agree. -/
def n5CyclicBoxCut (W : Type) [DecidableEq W] (N : ℕ) [NeZero N]
    (u : Fin k → ℤ) (side : ℕ) (c : ℂ) :
    Matrix (W × (Fin k → Fin N)) (W × (Fin k → Fin N)) ℂ :=
  Matrix.of fun i j => if ∀ t, (i.2 t).val / side = (j.2 t).val / side then
    registerShift W (c • tensorCyclicShift N u) i j else 0

private theorem n5ScaledCycle (W : Type) [DecidableEq W] (u : Fin k → ℤ) (c : ℂ) :
    registerShift W (c • tensorCyclicShift N u) =
      insideMatrix W (shiftLetters N (-u)) c := by
  rw [← shiftLetters_symm]
  apply Matrix.ext
  rintro ⟨w,i⟩ ⟨v,j⟩
  have hit : i = (shiftLetters N u).symm j ↔ shiftLetters N u i = j :=
    (shiftLetters N u).eq_symm_apply
  by_cases h : shiftLetters N u i = j
  · simp [registerShift,insideMatrix,Prod.ext_iff,tensorCyclicShift_letters,hit,h]
  · simp [registerShift,insideMatrix,Prod.ext_iff,tensorCyclicShift_letters,hit,h]

theorem n5CyclicBoxCut_eq (W : Type) [DecidableEq W] (u : Fin k → ℤ) (side : ℕ) (c : ℂ) :
    n5CyclicBoxCut W N u side c = subboxInside W (shiftLetters N (-u)) side c := by
  unfold n5CyclicBoxCut subboxInside
  rw [n5ScaledCycle]

/-- Transport the entire station assertion along equality of finite enumerations
before specializing the register index. Both matrix actions use the same enumeration. -/
private theorem n5StationWithEnumeration {U Z R V L Label Shift : Type} {m : ℕ}
    [Fintype R] [Fintype U] [Fintype Z]
    (T : V → Matrix U U ℂ) (u : L → (R → Fin m) → Z → V) (l : Bool → L)
    (box : R → Fin m → Label) (chosen : R → Label)
    (M : R → Shift → Matrix (Fin m) (Fin m) ℂ)
    (zero : ∀ r a i j, box r i ≠ box r j → M r a i j = 0)
    (budget s : ℕ) (count : Fin s → ℕ) (hn : ∀ i, count i ≤ 3 * budget)
    (word : ∀ i, Fin (count i) → List (Bool ⊕ (R × Shift)))
    (weight : ∀ i, Fin (count i) → ℂ)
    (D : Fin s → Module.End ℂ (N5Product U Z R (Fin m) → ℂ)) :
    ∀ enum : Fintype (N5Product U Z R (Fin m)),
    letI : Fintype (N5Product U Z R (Fin m)) := enum
    let B := n5CommonBox U Z box chosen
    let P := n5BoxProjection U Z box chosen
    let coupling := fun b => (n5InnerBoxLetter T u l b).mulVecLin
    let shift := fun r a => (n5Lift U Z r (M r a)).mulVecLin
    ∃ hc : ∀ b, ∀ x ∈ B, coupling b x ∈ B,
    P.comp P = P ∧ LinearMap.range P = B ∧
    (∀ x, x ∈ LinearMap.range P ↔ ∀ k i, box k (i.2.2 k) ≠ chosen k → x i = 0) ∧
    (∀ r a, P.comp (shift r a) = (shift r a).comp P) ∧
    ∃ hs : ∀ r a, ∀ x ∈ B, shift r a x ∈ B,
    let main := fun i j => weight i j • boxWord1712 B
      (fun b => restrictBox1720 B (coupling b) (hc b))
      (fun r a => restrictBox1720 B (shift r a) (hs r a)) (word i j)
    let ambient := fun i j => weight i j •
      ((word i j).map (Sum.elim coupling (fun u => shift u.1 u.2))).prod
    ∃ term : ∀ i, Option (Fin (count i)) → (B →ₗ[ℂ] (N5Product U Z R (Fin m) → ℂ)),
      (∀ i, term i none = (D i).comp B.subtype) ∧
      (∀ i j, term i (some j) = B.subtype.comp (main i j)) ∧
      (∀ i j, term i (some j) = (ambient i j).comp B.subtype) ∧
      (∀ i, (∑ j, term i j) = (D i).comp B.subtype +
        ∑ j, (ambient i j).comp B.subtype) ∧
      (∀ i (x : B), (∑ j, term i j) x = D i (B.subtype x) +
        ∑ j, weight i j •
          ((word i j).map (Sum.elim coupling (fun u => shift u.1 u.2))).prod (B.subtype x)) ∧
      (∀ i, count i = 0 → (∑ j, term i j) = (D i).comp B.subtype) ∧
      (∀ i, Fintype.card (Option (Fin (count i))) ≤ 3 * budget + 1) ∧
      Fintype.card ((i : Fin s) → Option (Fin (count i))) ≤ (3 * budget + 1)^s := by
  let standard : Fintype (N5Product U Z R (Fin m)) := inferInstance
  intro enum
  have h : enum = standard := Subsingleton.elim _ _
  subst enum
  exact n5TwoBoxCouplings T u l box chosen M zero budget s count hn word weight D

variable {X Λ W V L Shift : Type}
    [Fintype X] [Fintype Λ] [Fintype W] [DecidableEq X] [DecidableEq Λ] [DecidableEq W]

theorem n5CyclicBoxStations
    (T : V → Matrix X X ℂ) (u : L → (Fin k → Fin N) → (Λ × W) → V) (l : Bool → L)
    (chosen : Fin k → ℕ) (side : ℕ) (hs : 0 < side) (hnSide : side ≤ N)
    (b : Fin k → Shift → ℤ) (c : Fin k → Shift → ℂ)
    (budget s : ℕ) (count : Fin s → ℕ) (hn : ∀ i, count i ≤ 3 * budget)
    (word : ∀ i, Fin (count i) → List (Bool ⊕ (Fin k × Shift)))
    (weight : ∀ i, Fin (count i) → ℂ)
    (D : Fin s → Module.End ℂ (N5Product X (Λ × W) (Fin k) (Fin N) → ℂ)) :
    let box := fun (_ : Fin k) (i : Fin N) => i.val / side
    let offset := fun r a => (Pi.single r (b r a) : Fin k → ℤ)
    let σ := fun r a => n5ColumnCycle N (b r a)
    let M := fun r a => n5SingleMatrix (σ r a) side (c r a)
    let cut := fun r a => n5CyclicBoxCut W N (offset r a) side (c r a)
    let order := n5SingleOrder X Λ W k N
    (∀ r a, n5SinglePerm r (σ r a) = shiftLetters N (-(offset r a))) ∧
    (∀ r a i j, M r a i j = if box r i = box r j then
      c r a * cyclicShift N (b r a) i j else 0) ∧
    (∀ r a i j, box r i ≠ box r j → M r a i j = 0) ∧
    (∀ r a i j, cut r a i j =
      if ∀ t, box t (i.2 t) = box t (j.2 t) then
        (if i.1 = j.1 then c r a * tensorCyclicShift N (offset r a) i.2 j.2 else 0) else 0) ∧
    (∀ r a, (registerShift X (registerShift Λ (cut r a))).submatrix order order =
      n5Lift X (Λ × W) r (M r a)) ∧
    (∀ r a, (registerShift X (registerShift Λ
        (registerShift W (c r a • tensorCyclicShift N (offset r a)))) -
      registerShift X (registerShift Λ (cut r a))).rank * side ≤
      Fintype.card (X × Λ × W × (Fin k → Fin N)) * (2 * ∑ t, (offset r a t).natAbs)) ∧
    let B := n5CommonBox X (Λ × W) box chosen
    let P := n5BoxProjection X (Λ × W) box chosen
    let coupling := fun b => (n5InnerBoxLetter T u l b).mulVecLin
    let shift := fun r a => (n5Lift X (Λ × W) r (M r a)).mulVecLin
    ∃ hc : ∀ b, ∀ x ∈ B, coupling b x ∈ B,
    P.comp P = P ∧ LinearMap.range P = B ∧
    (∀ x, x ∈ LinearMap.range P ↔ ∀ k i, box k (i.2.2 k) ≠ chosen k → x i = 0) ∧
    (∀ r a, P.comp (shift r a) = (shift r a).comp P) ∧
    ∃ hs : ∀ r a, ∀ x ∈ B, shift r a x ∈ B,
    let main := fun i j => weight i j • boxWord1712 B
      (fun b => restrictBox1720 B (coupling b) (hc b))
      (fun r a => restrictBox1720 B (shift r a) (hs r a)) (word i j)
    let ambient := fun i j => weight i j •
      ((word i j).map (Sum.elim coupling (fun u => shift u.1 u.2))).prod
    ∃ term : ∀ i, Option (Fin (count i)) → (B →ₗ[ℂ] (N5Product X (Λ × W) (Fin k) (Fin N) → ℂ)),
      (∀ i, term i none = (D i).comp B.subtype) ∧
      (∀ i j, term i (some j) = B.subtype.comp (main i j)) ∧
      (∀ i j, term i (some j) = (ambient i j).comp B.subtype) ∧
      (∀ i, (∑ j, term i j) = (D i).comp B.subtype +
        ∑ j, (ambient i j).comp B.subtype) ∧
      (∀ i (x : B), (∑ j, term i j) x = D i (B.subtype x) +
        ∑ j, weight i j •
          ((word i j).map (Sum.elim coupling (fun u => shift u.1 u.2))).prod (B.subtype x)) ∧
      (∀ i, count i = 0 → (∑ j, term i j) = (D i).comp B.subtype) ∧
      (∀ i, Fintype.card (Option (Fin (count i))) ≤ 3 * budget + 1) ∧
      Fintype.card ((i : Fin s) → Option (Fin (count i))) ≤ (3 * budget + 1)^s := by
  intro box offset σ M cut order
  have perm : ∀ r a, n5SinglePerm r (σ r a) = shiftLetters N (-(offset r a)) :=
    fun r a => n5CyclicSinglePerm r (b r a)
  have single (r : Fin k) (a : Shift) :=
    n5SingleRegisterInside X Λ W r (σ r a) side (c r a)
  have zero : ∀ r a i j, box r i ≠ box r j → M r a i j = 0 :=
    fun r a => (single r a).2.2.1
  refine ⟨perm,fun r a => n5CyclicMatrixEntry (b r a) (c r a) side,zero,?_,?_,?_,?_⟩
  · intro r a i j
    simp only [cut,n5CyclicBoxCut,Matrix.of_apply,registerShift,Matrix.smul_apply,smul_eq_mul,box]
  · intro r a
    unfold cut
    rw [n5CyclicBoxCut_eq,← perm r a]
    exact (single r a).2.2.2
  · intro r a
    unfold cut
    rw [n5ScaledCycle,n5CyclicBoxCut_eq]
    simpa only [Pi.neg_apply,Int.natAbs_neg] using
      subboxInside_rank X Λ W N side (-(offset r a)) (c r a) hs hnSide
  · exact n5StationWithEnumeration T u l box chosen M zero budget s count hn
      word weight D (inferInstance : Fintype (N5Product X (Λ × W) (Fin k) (Fin N)))

#print axioms n5CyclicBoxStations
end
end Q484.Tensor
