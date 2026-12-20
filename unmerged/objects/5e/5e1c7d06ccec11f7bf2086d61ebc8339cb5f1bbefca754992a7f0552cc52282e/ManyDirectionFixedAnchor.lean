import Q484.JointCrystal.ManyDirectionImageRange
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Crystal MvPolynomial
variable {I : Type} [Fintype I] [DecidableEq I]
    (p : MvPolynomial (Empty ⊕ Slots I) ℚ)

theorem manyNodeDirection_anchor {D M : ℕ} (a : ManyNode I D) (b : ManyNode I M)
    (h : manyNodeNat a = manyNodeNat b) :
    manyNodeDirectionMap p a = manyNodeDirectionMap p b := by
  have he : manyNodeMatrix ℚ a = manyNodeMatrix ℚ b := by
    unfold manyNodeMatrix
    rw [h]
  funext j
  unfold manyNodeDirectionMap manyGridValueOver
  rw [he]

theorem manyDirectionFixedAnchor (anchor : I → Fin 5 → ℕ) :
    ∃ b : ℕ, 0 < b ∧ ∃ L : Option (Letter I) → MvPolynomial (I × Fin 5) ℤ,
      ∀ {D : ℕ} (a : ManyNode I D), manyNodeNat a = anchor →
        ∀ (y : ManyNode I D) j,
          (eval (fun t : I × Fin 5 => ((y t.1 t.2).val : ℤ)) (L j) : ℤ) =
            (b:ℚ) * manyDirectionPoint p a y j := by
  let M := Finset.univ.sup fun i => Finset.univ.sup (anchor i)
  obtain ⟨a₀,ha₀⟩ := manyNode_exists (D:=M) anchor (by
    intro i j
    exact (Finset.le_sup (f:=anchor i) (Finset.mem_univ j)).trans
      (Finset.le_sup (f:=fun i => Finset.univ.sup (anchor i)) (Finset.mem_univ i)))
  obtain ⟨b,L,hb,hL,_⟩ := manyNodeDirection_clear p a₀
  refine ⟨b,hb,L,?_⟩
  intro D a ha y j
  have hcast (q : MvPolynomial (I × Fin 5) ℤ) :
      (eval (fun t : I × Fin 5 => ((y t.1 t.2).val : ℤ)) q : ℤ) =
        eval (manyNaturalPoint y) (MvPolynomial.map (Int.castRingHom ℚ) q) := by
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add q r hq hr => simp only [map_add,Int.cast_add,hq,hr]
    | mul_X q i hq => simp only [map_mul,Int.cast_mul,hq,map_X,eval_X,manyNaturalPoint,Int.cast_natCast]
  rw [hcast,hL,manyNodeDirection_anchor p a₀ a (ha₀.trans ha.symm),map_nsmul,
    nsmul_eq_mul,manyNodeDirectionMap_eval]

#print axioms manyDirectionFixedAnchor
end Q484.JointCrystal
