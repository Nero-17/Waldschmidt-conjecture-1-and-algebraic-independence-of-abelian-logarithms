import Q484.SignedFull.FamilyTheorem
import Q484.Signed.CrystalScale

namespace Q484.Signed
open Q484.Crystal Module

set_option maxHeartbeats 2500000 in
theorem CMFamilyTheorem.actualSigns {I F L : Type} {ι : I → Type}
    [Field F] [Field L] [CharZero L] [Algebra F L]
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    {T : Matrix (Fin 2) (Fin 2) L} {Ti : I → Matrix (Fin 2) (Fin 2) L}
    {q : ∀ i, ι i → L} {H : ∀ i, Sym2 (ι i) → L} {p : ℕ} {a : I → ℤ}
    (h : CMFamilyTheorem F T Ti q H p a)
    (d : I → F) (m : I → ℕ) (hd : ∀ i, d i ≠ 0) (hm : ∀ i, m i ≠ 0)
    (hb : ∀ i, Ti i 1 0 ≠ 0) :
    let y := fun j : I × Bool =>
      ((-2 / algebraMap F L (d j.1)) • ((Matrix.of fun i k => H j.1 s(i,k)) +
        rationalSignedSlope p (a j.1) (Ti j.1 0 0) (Ti j.1 1 0) j.2 •
          Matrix.vecMulVec (q j.1) (q j.1))).det / (m j.1 : L)^2
    (∃ exception : Option (I × Bool), AlgebraicIndependent (matrixField F T)
      (fun j : {j : I × Bool // some j ≠ exception} => y j.val)) ∧
    Set.Subsingleton {j | y j = 0} := by
  intro y
  let M := algebraicClosure (matrixField F T) L
  let e (i : I) (j : Fin 2) : matrixField F T :=
    ⟨Ti i j 0,by rw [h.1 i]; exact matrixField_entry F (Ti i) j 0⟩
  let α : I → M := fun i => algebraMap (matrixField F T) M (e i 0)
  let β : I → M := fun i => algebraMap (matrixField F T) M (e i 1)
  let l : I → M := fun i => -2 / algebraMap (matrixField F T) M (algebraMap F (matrixField F T) (d i))
  have hl : ∀ i, l i ≠ 0 := fun i =>
    div_ne_zero (by norm_num) (by simp [hd i])
  have hβ : ∀ i, β i ≠ 0 := by
    intro i hi
    apply hb i
    exact (congrArg (algebraMap M L) hi).trans (map_zero _)
  have out := h.2.2.2 l (fun i => (m i : M)) α β hl
    (fun i => Nat.cast_ne_zero.mpr (hm i)) hβ
  let z := fun j : I × Bool => signedRegulator (q j.1) (H j.1)
    (l j.1 ^ Fintype.card (ι j.1) / (m j.1 : M)^2)
    (rationalSignedSlope p (a j.1) (α j.1) (β j.1) j.2)
  have hz : z = y := by
    funext j
    have hd' : algebraMap M L (algebraMap (matrixField F T) M (algebraMap F (matrixField F T) (d j.1))) = algebraMap F L (d j.1) :=
      rfl
    simp only [z,y,signedRegulator_det,l,rationalSignedSlope,signedSlope,
      apply_ite (algebraMap M L),map_div₀,map_neg,map_ofNat,map_intCast,map_natCast,
      map_sub,map_one,map_pow,hd']
    rfl
  obtain ⟨exception,hi⟩ := out.1
  rw [← hz]
  exact ⟨⟨exception,hi.restrictScalars (algebraMap (matrixField F T) M).injective⟩,out.2.1⟩

#print axioms CMFamilyTheorem.actualSigns
end Q484.Signed
