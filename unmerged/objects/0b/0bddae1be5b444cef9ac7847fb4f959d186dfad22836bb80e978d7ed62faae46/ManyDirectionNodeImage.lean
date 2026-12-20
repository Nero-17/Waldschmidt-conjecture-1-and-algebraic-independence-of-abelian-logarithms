import Q484.JointCrystal.ManyDirectionPolynomial
import Q484.General.Clear
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Crystal MvPolynomial Matrix
noncomputable section
set_option maxHeartbeats 3600000
variable {I : Type} [Fintype I] [DecidableEq I] {D : ℕ}
    (p : MvPolynomial (Empty ⊕ Slots I) ℚ) (a y : ManyNode I D)

def manyNaturalPoint (y : ManyNode I D) (j : I × Fin 5) : ℚ := (y j.1 j.2).val

def manyVariableFrame (s : I) : Frame (MvPolynomial (I × Fin 5) ℚ) :=
  let U := fun i => !![(1 : MvPolynomial (I × Fin 5) ℚ), X (s,i);0,1]
  let L := fun i => !![(1 : MvPolynomial (I × Fin 5) ℚ), 0;X (s,i),1]
  U 0 * L 1 * U 2 * L 3 * U 4

theorem manyVariableFrame_eval (s : I) (i j : Fin 2) :
    eval (manyNaturalPoint y) (manyVariableFrame s i j) = manyNodeMatrix ℚ y s i j := by
  fin_cases i <;> fin_cases j <;>
    simp [manyNaturalPoint,manyVariableFrame,manyNodeMatrix,manyNodeNat,
      fiveShears,upperShear,lowerShear,Matrix.mul_apply,Fin.sum_univ_two]

def manyVariableJet (I : Type) [DecidableEq I] :=
  leftFamily (fun s : Option I => s.elim 1 manyVariableFrame)

theorem manyVariableJet_eval :
    (manyVariableJet I).map (eval (manyNaturalPoint y)) = manyJetBlock (manyNodeMatrix ℚ y) := by
  ext ⟨s,i,j⟩ ⟨t,k,l⟩
  simp only [manyVariableJet,manyJetBlock,leftFamily,Matrix.map_apply,Matrix.of_apply]
  split <;> cases s <;> simp [Matrix.one_apply,manyVariableFrame_eval,apply_ite]

def manyVariableEquation (p : MvPolynomial (Empty ⊕ Slots I) ℚ) : MvPolynomial (I × Fin 5) ℚ :=
  aeval (Sum.elim Empty.elim (fun t : Slots I => manyVariableFrame t.1 t.2.1 t.2.2)) p

theorem manyVariableEquation_eval :
    eval (manyNaturalPoint y) (manyVariableEquation p) = manyGridValueOver ℚ p y := by
  have he : (aeval (manyNaturalPoint y) : MvPolynomial (I × Fin 5) ℚ →ₐ[ℚ] ℚ).comp
      (aeval (Sum.elim Empty.elim (fun t : Slots I => manyVariableFrame t.1 t.2.1 t.2.2)) :
        MvPolynomial (Empty ⊕ Slots I) ℚ →ₐ[ℚ] MvPolynomial (I × Fin 5) ℚ) =
      aeval (manyEntries Empty.elim (manyNodeMatrix ℚ y)) := by
    ext t
    rcases t with t | ⟨s,i,j⟩
    · exact t.elim
    · simp only [AlgHom.comp_apply,aeval_X,Sum.elim_inr]
      simpa [manyEntries,aeval_eq_eval] using manyVariableFrame_eval y s i j
  simpa only [AlgHom.comp_apply,aeval_eq_eval,manyVariableEquation,manyGridValueOver] using
    DFunLike.congr_fun he p

def manyNodeDirectionMap (j : Option (Letter I)) : MvPolynomial (I × Fin 5) ℚ :=
  j.elim (manyVariableEquation p * C (manyGridValueOver ℚ p a)⁻¹)
    ((manyVariableJet I).adjugate *ᵥ
      (fun t => C ((manyJetBlock (manyNodeMatrix ℚ a) *ᵥ manyDirection I ℚ) t)))

theorem manyNodeDirectionMap_eval (j : Option (Letter I)) :
    eval (manyNaturalPoint y) (manyNodeDirectionMap p a j) = manyDirectionPoint p a y j := by
  have he : (manyVariableJet I).adjugate.map (eval (manyNaturalPoint y)) =
      (manyJetBlock (manyNodeMatrix ℚ y)).adjugate :=
    ((eval (manyNaturalPoint y)).map_adjugate (manyVariableJet I)).trans
      (congrArg Matrix.adjugate (manyVariableJet_eval y))
  cases j with
  | none => simp [manyNodeDirectionMap,manyDirectionPoint,manyWordPoint,manyVariableEquation_eval,div_eq_mul_inv]
  | some j =>
    simp only [manyNodeDirectionMap,manyDirectionPoint,manyWordPoint,Option.elim_some,← he,
      Matrix.mulVec,dotProduct,map_sum,map_mul,eval_C,Matrix.map_apply]

theorem manyNodeDirection_clear :
    ∃ (b : ℕ) (L : Option (Letter I) → MvPolynomial (I × Fin 5) ℤ), 0 < b ∧
      (∀ j, MvPolynomial.map (Int.castRingHom ℚ) (L j) = b • manyNodeDirectionMap p a j) ∧
      ∀ (z : ManyNode I D) j, eval₂Hom (Int.castRingHom ℚ) (manyNaturalPoint z) (L j) =
        (b:ℚ) * manyDirectionPoint p a z j := by
  let T : Matrix (Option (Letter I)) (Option (Letter I)) (MvPolynomial (I × Fin 5) ℚ) :=
    Matrix.of fun i _ => manyNodeDirectionMap p a i
  obtain ⟨b,L,hb,hL⟩ := Q484.General.clear_matrix T
  refine ⟨b,fun j => L j j,hb,fun j => hL j j,?_⟩
  intro z j
  change eval₂ (Int.castRingHom ℚ) (manyNaturalPoint z) (L j j) = _
  have hl : MvPolynomial.map (Int.castRingHom ℚ) (L j j) = b • manyNodeDirectionMap p a j := hL j j
  rw [eval₂_eq_eval_map,hl,map_nsmul,nsmul_eq_mul,manyNodeDirectionMap_eval]

#print axioms manyNodeDirectionMap_eval
#print axioms manyNodeDirection_clear
end
end Q484.JointCrystal



